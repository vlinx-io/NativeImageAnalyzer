package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.logging.Logger

/**
 * 纯判断区域：从某个分支开始，只读内存、不写内存、不调用，所有出路都落在两个块上的一段代码。
 * JDK 方法内联后常留下这种区域，例如 String.equals 展开成身份比较、coder 比较、长度比较、逐字节比较。
 *
 * 认定靠执行，不靠比对形状：在模拟内存里放上构造好的字符串，逐条解释这段机器码的 SSA，
 * 看它从哪个出口出去。候选 API 在全部测试输入上都与之一致，才把整段换成一次 API 调用。
 * 测试输入只由区域里出现的常量和通用字符串池构成，与样本无关。
 */
internal class PureRegions(private val f: SsaFunction, private val binary: BinaryFile) {

    private val abi = f.abi
    private val debug = System.getenv("NIA_REGION_DEBUG") == "1"
    private val trace = System.getenv("NIA_REGION_TRACE") == "1"

    /** 认定的区域：head 的分支换成 predicate，走 yes/no 两个出口 */
    class Region(val head: Long, val blocks: Set<Long>, val yes: Long, val no: Long, val predicate: Expr.Apply,
                 val phiInputs: Map<SsaValue, Expr>, val returnReplacement: Pair<Long, Expr>? = null)

    private data class ReturnTail(val tailBlock: Long, val retBlock: Long, val retExpr: Expr)

    // ---------------------------------------------------------------- 区域枚举

    private fun isPureArrayEqualsCall(st: Stmt): Boolean {
        if (st !is Stmt.Call) return false
        val name = st.site.target?.let { binary.svmMapping().getMethodName(it) } ?: return false
        return name in setOf(
            "com.oracle.svm.graal.stubs.SVMIntrinsicStubsGen.arrayRegionEqualsS1S1",
            "java.lang.StringUTF16.compareToCIImpl",
            "java.lang.StringUTF16.indexOfNonWhitespace",
            "java.lang.StringLatin1.regionMatchesCI",
            "java.lang.StringLatin1.regionMatchesCI_UTF16",
            "java.lang.StringUTF16.regionMatchesCI",
            "java.lang.StringUTF16.regionMatchesCI_Latin1"
        )
    }

    private fun pureCallArgRegs(st: Stmt.Call): List<Loc> =
        when (st.site.target?.let { binary.svmMapping().getMethodName(it) }) {
            "java.lang.StringUTF16.compareToCIImpl" -> (0..5).map { abi.intArg(it) }
            "java.lang.StringUTF16.indexOfNonWhitespace" -> listOf(abi.intArg(0))
            else -> (0..4).map { abi.intArg(it) }
        }

    private fun isCallClobber(st: Stmt): Boolean =
        st is Stmt.Assign && (st.value.def as? Expr.Unknown)?.reason == "clobbered by call"

    private fun pure(b: SsaBlock) = b.stmts.all { it is Stmt.Assign || it is Stmt.Branch || isPureArrayEqualsCall(it) }

    private fun succ(b: Long): List<Long> = f.blocks[b]?.succ?.filter { it in f.blocks } ?: emptyList()

    fun collapse(): SsaFunction {
        val found = ArrayList<Region>()
        for (h in f.blocks.keys) {
            val blk = f.blocks.getValue(h)
            val isFallthroughLoadHead = blk.succ.size == 1 && pure(blk) &&
                blk.stmts.any { it is Stmt.Assign && it.value.def?.let(::hasLoad) == true }
            if (blk.stmts.lastOrNull() !is Stmt.Branch && !isFallthroughLoadHead) continue
            regionsAt(h)?.let(found::add)
        }
        if (found.isEmpty()) return f
        // 外层优先：互相重叠时保留块数多的
        val chosen = ArrayList<Region>()
        for (r in found.sortedByDescending { it.blocks.size }) {
            val span = r.blocks + r.head
            if (chosen.any { c -> (c.blocks + c.head).any { it in span } }) continue
            chosen.add(r)
        }
        var out = f
        for (r in chosen) out = apply(out, r)
        return out
    }

    private fun isSafepointSlowBlock(bid: Long, expectedBack: Long): Boolean {
        val sb = f.blocks[bid] ?: return false
        val cs = sb.stmts.filterIsInstance<Stmt.Call>()
        if (cs.isEmpty()) return false
        val allSp = cs.all { st ->
            val n = st.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
            n.contains("safepoint", ignoreCase = true) || n.contains("ThreadStatusTransition") || n.contains("enterSlowPathSafepointCheck")
        }
        return allSp && (sb.succ.isEmpty() || sb.succ == listOf(expectedBack))
    }

    private fun isR15Address(e: Expr): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n -> if (n is Expr.Entry && n.loc == abi.threadLoc) found = true; null }
        return found
    }

    private fun isR15Store(st: Stmt): Boolean = st is Stmt.Store && isR15Address(st.target)

    /**
     * Frontier block that computes a scalar return value (e.g. `setne al; movzx eax, al`) using only
     * pure assignments + optional `r15` safepoint poll store/branch and ends in `Stmt.Return(rax)`.
     */
    private fun returnTailOf(bid: Long): ReturnTail? {
        val blk = f.blocks[bid] ?: return null
        val (retBlk, bodyStmts) = when {
            blk.succ.isEmpty() && blk.stmts.lastOrNull() is Stmt.Return ->
                blk to blk.stmts.dropLast(1)
            blk.stmts.lastOrNull() !is Stmt.Branch && blk.succ.size == 1 -> {
                val rb = f.blocks[blk.succ.single()] ?: return null
                if (rb.phis.isNotEmpty() || rb.succ.isNotEmpty() || rb.stmts.lastOrNull() !is Stmt.Return) return null
                if (rb.stmts.dropLast(1).any { !(it is Stmt.Assign && it.value.def?.let(::hasLoad) != true) && !isR15Store(it) }) return null
                rb to blk.stmts
            }
            blk.stmts.lastOrNull() is Stmt.Branch -> {
                val br = blk.stmts.last() as Stmt.Branch
                val candRet = listOf(br.fallthrough, br.taken).firstOrNull { sid ->
                    val sb = f.blocks[sid]
                    sb != null && sb.phis.isEmpty() && sb.succ.isEmpty() && sb.stmts.lastOrNull() is Stmt.Return &&
                        sb.stmts.dropLast(1).all { (it is Stmt.Assign && it.value.def?.let(::hasLoad) != true) || isR15Store(it) }
                } ?: return null
                val other = if (candRet == br.fallthrough) br.taken else br.fallthrough
                if (!isSafepointSlowBlock(other, candRet)) return null
                f.blocks.getValue(candRet) to blk.stmts.dropLast(1)
            }
            else -> return null
        }
        if (bodyStmts.any { it !is Stmt.Assign && !isR15Store(it) }) return null
        val ret = retBlk.stmts.lastOrNull() as? Stmt.Return ?: return null
        val rax = ret.env[abi.intRetLoc] ?: return null
        return ReturnTail(bid, retBlk.start, rax)
    }

    /** 以 h 的分支为入口的所有候选(yes, no)里，通过执行核验的最大那个 */
    private fun regionsAt(h: Long): Region? {
        val inner = LinkedHashSet<Long>(); val frontier = LinkedHashSet<Long>()
        val todo = ArrayDeque(succ(h))
        while (todo.isNotEmpty()) {
            val b = todo.removeFirst()
            if (b == h || b in inner || b in frontier) continue
            val blk = f.blocks[b] ?: continue
            if (pure(blk) && inner.size < 48) { inner.add(b); todo.addAll(succ(b)) } else frontier.add(b)
        }
        // Unify tail-duplicated pure `Stmt.Return` frontier blocks (including GraalVM safepoint-polled
        // returns `blk -> [retBlk, safepointSlowPath]`) that all return the exact same canonical
        // pre-region value (e.g. GraalVM tail-duplicating `return type;` across true exits of `String.equals`).
        val retAlias = HashMap<Long, Long>()
        run {
            val retGroups = LinkedHashMap<Any, MutableList<Pair<Long, Boolean>>>()
            fun canonicalReturnKey(blk: SsaBlock): Pair<Any, Boolean>? {
                if (blk.phis.isNotEmpty()) return null
                val (retBlk, preambleStmts) = when {
                    blk.succ.isEmpty() && blk.stmts.lastOrNull() is Stmt.Return ->
                        blk to blk.stmts.dropLast(1)
                    blk.stmts.lastOrNull() is Stmt.Branch -> {
                        val br = blk.stmts.last() as Stmt.Branch
                        val candRet = listOf(br.fallthrough, br.taken).firstOrNull { sid ->
                            val sb = f.blocks[sid]
                            sb != null && sb.succ.isEmpty() && sb.stmts.lastOrNull() is Stmt.Return &&
                                sb.stmts.dropLast(1).all { it is Stmt.Assign && it.value.def?.let(::hasLoad) != true }
                        } ?: return null
                        val other = if (candRet == br.fallthrough) br.taken else br.fallthrough
                        if (!isSafepointSlowBlock(other, candRet)) return null
                        f.blocks.getValue(candRet) to blk.stmts.dropLast(1)
                    }
                    else -> return null
                }
                val ret = retBlk.stmts.lastOrNull() as? Stmt.Return ?: return null
                fun isSafepointPreambleStmt(st: Stmt): Boolean = when (st) {
                    is Stmt.Assign -> st.value.loc == Loc.Flags || st.value.def?.let(::hasLoad) != true ||
                        st.value.def.toString().contains(abi.threadReg)
                    is Stmt.Store -> st.target.toString().contains(abi.threadReg)
                    is Stmt.Call -> st.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty().let { n ->
                        n.contains("safepoint", ignoreCase = true) || n.contains("ThreadStatusTransition") || n.contains("enterSlowPathSafepointCheck")
                    }
                    else -> false
                }
                if (preambleStmts.any { !isSafepointPreambleStmt(it) }) return null
                val raw = ret.env[abi.intRetLoc] ?: ret.env[abi.fpRetLoc] ?: return ("VOID" to true)
                var cur: Expr = raw
                val seen = HashSet<SsaValue>()
                var directOutside = true
                val localBlocks = setOf(blk.start, retBlk.start)
                while (cur is Expr.Use && (cur.value.block in localBlocks || cur.value.block in inner)) {
                    if (!seen.add(cur.value)) return null
                    if (cur.value.block in inner) directOutside = false
                    val d = cur.value.def
                    if (d is Expr.Use || d is Expr.Entry || d is Expr.Const) {
                        cur = d
                    } else if (cur.value.isPhi) {
                        val ins = cur.value.phiInputs?.values?.distinct() ?: return null
                        cur = ins.singleOrNull() ?: return null
                    } else return null
                }
                var bad = false
                SsaBuilder.rewrite(cur) { n ->
                    if (n is Expr.Use && (n.value.block in localBlocks || n.value.block in inner)) bad = true
                    null
                }
                if (bad) return null
                return cur to directOutside
            }
            for (b in frontier) {
                val blk = f.blocks[b] ?: continue
                val (key, direct) = canonicalReturnKey(blk) ?: continue
                retGroups.getOrPut(key) { ArrayList() }.add(b to direct)
            }
            for (group in retGroups.values) {
                if (group.size < 2) continue
                val rep = (group.firstOrNull { it.second } ?: group.first()).first
                for ((bid, _) in group) if (bid != rep) retAlias[bid] = rep
            }
        }
        val candidates = (inner + frontier.filter { it !in retAlias }).toList()
        var best: Region? = null
        for (i in candidates.indices) for (j in i + 1 until candidates.size) {
            val a = candidates[i]; val b = candidates[j]
            val region = closure(h, a, b, inner, retAlias) ?: continue
            if (best != null && best.blocks.size >= region.size) continue
            verify(h, region, a, b, retAlias)?.let { best = it }
        }
        // 单出口的“值区域”：出口处有一个 phi 的值由区域算出(内联 equals 的结果流向汇合点)
        for (t in candidates) {
            val region = closure(h, t, t, inner, retAlias) ?: continue
            val current = best
            if (current != null && current.blocks.size >= region.size) continue
            verify(h, region, t, t, retAlias)?.let { best = it }
        }
        // 单出口的“返回值区域”：出口尾块计算出布尔结果并直接 return(例如 lambda `s -> !s.isBlank()`)
        for (t in frontier) {
            val rt = returnTailOf(t) ?: continue
            val baseRegion = closure(h, t, t, inner, retAlias) ?: continue
            if (f.blocks.getValue(t).pred.any { it != h && it !in baseRegion }) continue
            if (rt.retBlock != t && f.blocks.getValue(rt.retBlock).pred.any { it != t && !isSafepointSlowBlock(it, rt.retBlock) }) continue
            val fullSize = baseRegion.size + 1
            val current = best
            if (current != null && current.blocks.size >= fullSize) continue
            verifyReturnTail(h, baseRegion, rt)?.let { best = it }
        }
        return best
    }

    private fun isImplicitNpeBlock(bid: Long): Boolean {
        val blk = f.blocks[bid] ?: return false
        val calls = blk.stmts.filterIsInstance<Stmt.Call>()
        return calls.isNotEmpty() && calls.first().site.target?.let { binary.svmMapping().getMethodName(it) }
            ?.let { it.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw") && it.contains("NullPointerException") } == true
    }

    /** 从 h 出发、不经过 a/b 能到的块；必须全是纯块、只能从 h 进入、出口只有 a 和 b(允许通往隐式 NPE 抛异常块) */
    private fun closure(h: Long, a: Long, b: Long, inner: Set<Long>, retAlias: Map<Long, Long> = emptyMap()): Set<Long>? {
        fun mapExit(s: Long): Long = retAlias[s] ?: s
        val r = LinkedHashSet<Long>()
        val todo = ArrayDeque(succ(h).filter { mapExit(it) != a && mapExit(it) != b && !isImplicitNpeBlock(it) })
        while (todo.isNotEmpty()) {
            val x = todo.removeFirst()
            if (x == h) return null
            if (x in r) continue
            if (x !in inner) return null
            r.add(x); todo.addAll(succ(x).filter { mapExit(it) != a && mapExit(it) != b && !isImplicitNpeBlock(it) })
        }
        if (r.isEmpty()) return null
        for (x in r) if (f.blocks.getValue(x).pred.any { it != h && it !in r }) return null
        val exits = (r + h).flatMap { x -> succ(x).filter { it !in r && !isImplicitNpeBlock(it) }.map(::mapExit) }.toSet()
        if (exits != setOf(a, b)) return null
        // 只读内存的区域才值得核验
        if (r.none { x -> f.blocks.getValue(x).stmts.any { st -> st is Stmt.Assign && st.value.def?.let(::hasLoad) == true } }) return null
        return r
    }

    private fun hasLoad(e: Expr): Boolean { var found = false; SsaBuilder.rewrite(e) { n -> if (n is Expr.Load) found = true; null }; return found }

    // ---------------------------------------------------------------- 区域外的值：常量、叶子(未知输入)、可展开的定义

    sealed interface Canon {
        data class Const(val value: Long) : Canon
        data class Leaf(val key: Any) : Canon
        data class Def(val value: SsaValue) : Canon
        data object Cycle : Canon
    }

    internal class CanonicalInputs(private val expandBlock: Long? = null, private val linear: (Expr) -> Long?) {
        private val memo = HashMap<SsaValue, Canon>()
        private var cycleHits = 0
        fun canon(v: SsaValue, stack: MutableSet<SsaValue> = HashSet()): Canon {
            memo[v]?.let { return it }
            val top = stack.isEmpty()
            if (!stack.add(v)) { cycleHits++; return Canon.Cycle }
            val generation = cycleHits
            val d = v.def
            val result: Canon = try { when {
                v.isPhi -> {
                    val ins = v.phiInputs!!.values.map { canonExpr(it, stack) }.filter { it != Canon.Cycle }.distinct()
                    ins.singleOrNull() ?: Canon.Leaf(v)
                }
                d is Expr.Use -> canon(d.value, stack)
                d == null || d is Expr.CallResult ||
                    (v.block != expandBlock && (d is Expr.Load || (d is Expr.Ext && !d.signed && d.a is Expr.Load))) -> Canon.Leaf(v)
                else -> linear(d)?.let { Canon.Const(it) } ?: Canon.Def(v)
            } } finally { stack.remove(v) }
            // Shared acyclic inputs are independent of the path. A result that
            // ignored a back edge is reusable only at the outermost query.
            if (top || cycleHits == generation) memo[v] = result
            return result
        }

        private fun canonExpr(e: Expr, stack: MutableSet<SsaValue>): Canon = when {
            e is Expr.Use -> canon(e.value, stack)
            e is Expr.Entry && !TargetAbi.isHeapBase(e.loc) -> Canon.Leaf(e)
            else -> linear(e)?.let { Canon.Const(it) } ?: Canon.Leaf(e)
        }
    }

    private inner class Scope(val head: Long, val region: Set<Long>, val returnTail: ReturnTail? = null) {
        private val inputs = CanonicalInputs(expandBlock = head, linear = ::linear)
        fun canon(v: SsaValue) = inputs.canon(v)
        fun inside(v: SsaValue) = v.block in region || (returnTail != null && v.block == returnTail.retBlock)

        /** k·r14 + c 形式的常量，k 只能是 0 或 1 */
        fun linear(e: Expr): Long? {
            fun lin(x: Expr, depth: Int): Pair<Long, Long>? {
                if (depth > 24) return null
                return when (x) {
                    is Expr.Const -> 0L to x.value
                    is Expr.Entry -> if (x.loc == abi.heapBaseLoc) 1L to 0L else null
                    is Expr.Use -> if (inside(x.value) || x.value.isPhi) null else x.value.def?.let { lin(it, depth + 1) }
                    is Expr.Binary -> {
                        val a = lin(x.a, depth + 1) ?: return null; val b = lin(x.b, depth + 1) ?: return null
                        when (x.op) {
                            BinOp.ADD -> (a.first + b.first) to (a.second + b.second)
                            BinOp.SUB -> (a.first - b.first) to (a.second - b.second)
                            else -> null
                        }
                    }
                    else -> null
                }
            }
            val (k, c) = lin(e, 0) ?: return null
            return when (k) { 0L -> c; 1L -> BASE + c; else -> null }
        }

        /** 区域内真正参与分支判断与纯数组比较调用的内部 SSA 值(排除跨调用暂存/恢复的无关 live-through 拷贝) */
        val activeValues: Set<SsaValue> by lazy {
            val act = HashSet<SsaValue>()
            val q = ArrayDeque<SsaValue>()
            fun seed(e: Expr?) {
                if (e != null) SsaBuilder.rewrite(e) { n ->
                    if (n is Expr.Trunc) {
                        val ins = when (val a = n.a) {
                            is Expr.Insert -> a
                            is Expr.Use -> a.value.def as? Expr.Insert
                            else -> null
                        }
                        if (ins != null && n.width <= ins.b.width) {
                            seed(ins.b)
                            return@rewrite Expr.Const(0, n.width)
                        }
                    }
                    if (n is Expr.Use && inside(n.value) && act.add(n.value)) q.add(n.value)
                    null
                }
            }
            (f.blocks.getValue(head).stmts.lastOrNull() as? Stmt.Branch)?.let { seed(it.cond) }
            for (b in region) {
                if (returnTail != null && b == returnTail.tailBlock) continue
                for (st in f.blocks.getValue(b).stmts) when (st) {
                    is Stmt.Branch -> seed(st.cond)
                    is Stmt.Call -> if (isPureArrayEqualsCall(st)) {
                        for (reg in pureCallArgRegs(st)) seed(st.site.env[reg])
                    }
                    else -> {}
                }
            }
            returnTail?.let { seed(it.retExpr) }
            while (q.isNotEmpty()) {
                val v = q.removeFirst()
                if (v.isPhi) v.phiInputs?.values?.forEach(::seed)
                else seed(v.def)
            }
            act
        }

        /** 区域内被出口 phi 引用(直接或间接)或参与分支判断的全部内部 SSA 值 */
        val blockActivePhis: Map<Long, List<SsaValue>> by lazy {
            region.associateWith { b -> f.blocks.getValue(b).phis.filter { it.loc != Loc.Flags && it in activeValues } }
        }

        val blockExecStmts: Map<Long, List<Pair<Stmt, Boolean>>> by lazy {
            val act = activeValues
            region.associateWith { b ->
                val isTail = returnTail != null && b == returnTail.tailBlock
                f.blocks.getValue(b).stmts.mapNotNull { st ->
                    when (st) {
                        is Stmt.Assign -> if (isCallClobber(st)) null
                            else if (trace && st.value.loc == Loc.Flags) st to true
                            else if (st.value.loc != Loc.Flags && st.value.width in 1..8) st to (st.value in act)
                            else null
                        is Stmt.Store -> if (isTail && isR15Store(st)) null else st to true
                        is Stmt.Branch, is Stmt.Return -> if (isTail) null else st to true
                        else -> st to true
                    }
                }
            }
        }

        /** 区域(含入口分支、参与判断的内部定义)读到的全部未知输入与字符串常量 */
        fun collect(exits: List<Pair<Long, Long>>): Pair<Set<Any>, Set<Long>>? {
            val leaves = LinkedHashSet<Any>(); val consts = LinkedHashSet<Long>()
            val seen = HashSet<SsaValue>()
            var bad = false
            fun visit(e: Expr) {
                SsaBuilder.rewrite(e) { n ->
                    if (n is Expr.Trunc) {
                        val ins = when (val a = n.a) {
                            is Expr.Insert -> a
                            is Expr.Use -> a.value.def as? Expr.Insert
                            else -> null
                        }
                        if (ins != null && n.width <= ins.b.width) {
                            visit(ins.b)
                            return@rewrite Expr.Const(0, n.width)
                        }
                    }
                    when (n) {
                        is Expr.Unknown, is Expr.Float, is Expr.Read -> bad = true
                        is Expr.Entry -> if (n.loc != abi.heapBaseLoc) leaves.add(n)
                        is Expr.Binary -> linear(n)?.let(consts::add)
                        is Expr.Use -> if (!inside(n.value) && seen.add(n.value)) when (val c = canon(n.value)) {
                            is Canon.Const -> consts.add(c.value)
                            is Canon.Leaf -> leaves.add(c.key)
                            is Canon.Def -> visit(c.value.def!!)
                            Canon.Cycle -> bad = true
                        }
                        else -> {}
                    }
                    null
                }
            }
            (f.blocks.getValue(head).stmts.lastOrNull() as? Stmt.Branch)?.let { visit(it.cond) }
            for (b in region) {
                val blk = f.blocks.getValue(b)
                val isTail = returnTail != null && b == returnTail.tailBlock
                for (p in blk.phis) if (p in activeValues) p.phiInputs!!.values.forEach(::visit)
                for (st in blk.stmts) when (st) {
                    is Stmt.Assign -> if (!isCallClobber(st) && st.value in activeValues) st.value.def?.let(::visit)
                    is Stmt.Branch -> if (!isTail) visit(st.cond)
                    is Stmt.Call -> if (isPureArrayEqualsCall(st)) {
                        for (reg in pureCallArgRegs(st)) {
                            st.site.env[reg]?.let(::visit)
                        }
                    }
                    else -> {}
                }
            }
            returnTail?.let { rt ->
                if (rt.retBlock != rt.tailBlock) {
                    for (st in f.blocks.getValue(rt.retBlock).stmts) {
                        if (st is Stmt.Assign && !isCallClobber(st) && st.value in activeValues) st.value.def?.let(::visit)
                    }
                }
                visit(rt.retExpr)
            }
            return if (bad) null else leaves to consts
        }
    }

    // ---------------------------------------------------------------- 核验

    /** 被测谓词的一个操作数：未知输入(每次测试绑定不同的串)或镜像堆里的字符串常量 */
    private sealed interface Operand {
        data class Input(val key: Any) : Operand
        data class Literal(val address: Long, val text: String) : Operand
    }

    private fun verify(h: Long, region: Set<Long>, a: Long, b: Long, retAlias: Map<Long, Long> = emptyMap()): Region? {
        val scope = Scope(h, region)
        val exits = (region + h).flatMap { x -> succ(x).filter { it !in region && !isImplicitNpeBlock(it) }.map { x to (retAlias[it] ?: it) } }
        val (leaves, consts) = scope.collect(exits) ?: run { if (debug) Logger.INFO("pure-region 0x${h.toString(16)} ${region.map { it.toString(16) }} a=${a.toString(16)} b=${b.toString(16)}: inputs not modeled"); return null }
        if (debug) Logger.INFO("pure-region 0x${h.toString(16)} ${region.map { it.toString(16) }} a=${a.toString(16)} b=${b.toString(16)} leaves=$leaves consts=${consts.map { (it - BASE).toString(16) }}")
        if (leaves.isEmpty() || leaves.size > 2) return null
        val literals = consts.mapNotNull { c ->
            val off = c - BASE
            (if (off > 0) binary.getInstanceFromHeap(off)?.value as? StringInstanceInfo else null)?.let { Operand.Literal(c, it.value) }
        }.distinct()
        val layout = stringLayout(literals) ?: return null
        val operands = leaves.map { Operand.Input(it) } + literals
        for (recv in operands) for (arg in operands) {
            if (recv == arg) continue
            val used = listOf(recv, arg).filterIsInstance<Operand.Input>().map { it.key }.toSet()
            if (used != leaves) continue
            for (ignoreCase in booleanArrayOf(false, true)) {
                val tester = Tester(scope, region, layout, exits, retAlias)
                val verdict = tester.equalsHypothesis(recv, arg, if (a == b) a else null, ignoreCase = ignoreCase) ?: continue
                val (yes, phis0) = verdict
                val no = if (a == b) a else if (yes == a) b else a
                val methodName = if (ignoreCase) "equalsIgnoreCase" else "equals"
                val desc = if (ignoreCase) "(Ljava/lang/String;)Z" else "(Ljava/lang/Object;)Z"
                val predicate = Expr.Apply("java.lang.String", methodName, desc, listOf(operandExpr(recv, scope), operandExpr(arg, scope)), 1)
                val phis = HashMap(phis0)
                tester.valueResult?.let { (p, tv, fv) ->
                    phis[p] = Expr.Select(predicate, Expr.Const(SsaBuilder.truncate(tv, p.width), p.width), Expr.Const(SsaBuilder.truncate(fv, p.width), p.width), p.width)
                }
                if (debug) Logger.INFO("pure-region 0x${h.toString(16)} blocks=${region.map { it.toString(16) }} yes=0x${yes.toString(16)} no=0x${no.toString(16)} $predicate value=${tester.valueResult}")
                val candidate = Region(h, region, yes, no, predicate, phis)
                if (!canApply(f, candidate)) {
                    if (debug) Logger.INFO("pure-region 0x${h.toString(16)} rejected in verify: live-out region phi")
                    return null
                }
                return candidate
            }
        }
        if (leaves.size == 1) {
            val recv = Operand.Input(leaves.single())
            val tester = Tester(scope, region, layout, exits, retAlias)
            val verdict = tester.isBlankHypothesis(recv, if (a == b) a else null)
            if (verdict != null) {
                val (yes, phis0) = verdict
                val no = if (a == b) a else if (yes == a) b else a
                val predicate = Expr.Apply("java.lang.String", "isBlank", "()Z", listOf(operandExpr(recv, scope)), 1)
                val phis = HashMap(phis0)
                tester.valueResult?.let { (p, tv, fv) ->
                    phis[p] = Expr.Select(predicate, Expr.Const(SsaBuilder.truncate(tv, p.width), p.width), Expr.Const(SsaBuilder.truncate(fv, p.width), p.width), p.width)
                }
                if (debug) Logger.INFO("pure-region 0x${h.toString(16)} blocks=${region.map { it.toString(16) }} yes=0x${yes.toString(16)} no=0x${no.toString(16)} $predicate value=${tester.valueResult}")
                val candidate = Region(h, region, yes, no, predicate, phis)
                if (canApply(f, candidate)) return candidate
                if (debug) Logger.INFO("pure-region 0x${h.toString(16)} rejected in verify: live-out region phi")
            }
            for (prefix in candidateStartsWithPrefixes(h, region, scope, literals, consts)) {
                val swTester = Tester(scope, region, layout, exits, retAlias)
                val swVerdict = swTester.startsWithHypothesis(recv, prefix, if (a == b) a else null) ?: continue
                val (yes, phis0) = swVerdict
                val no = if (a == b) a else if (yes == a) b else a
                val litExpr = Expr.Apply("java.lang.String", "literal", prefix, emptyList(), 8)
                val predicate = Expr.Apply("java.lang.String", "startsWith", "(Ljava/lang/String;)Z", listOf(operandExpr(recv, scope), litExpr), 1)
                val phis = HashMap(phis0)
                swTester.valueResult?.let { (p, tv, fv) ->
                    phis[p] = Expr.Select(predicate, Expr.Const(SsaBuilder.truncate(tv, p.width), p.width), Expr.Const(SsaBuilder.truncate(fv, p.width), p.width), p.width)
                }
                if (debug) Logger.INFO("pure-region 0x${h.toString(16)} blocks=${region.map { it.toString(16) }} yes=0x${yes.toString(16)} no=0x${no.toString(16)} $predicate value=${swTester.valueResult}")
                val candidate = Region(h, region, yes, no, predicate, phis)
                if (canApply(f, candidate)) return candidate
                if (debug) Logger.INFO("pure-region 0x${h.toString(16)} rejected in verify: live-out region phi")
            }
        }
        if (leaves.size == 2 && literals.isEmpty() && region.size >= 2 &&
            region.all { bId -> f.blocks.getValue(bId).stmts.none { it is Stmt.Call } } &&
            Hubs.of(binary).hub("java.time.LocalDate") != null &&
            (Hubs.of(binary).fixedFieldsSize("java.time.LocalDate") ?: 0) in 12..16
        ) {
            val leafOps = leaves.map { Operand.Input(it) }
            for ((recv, arg) in listOf(leafOps[0] to leafOps[1], leafOps[1] to leafOps[0])) {
                for (opName in listOf("isAfter", "isBefore", "isEqual")) {
                    val tester = Tester(scope, region, layout, exits, retAlias)
                    val verdict = tester.localDateHypothesis(recv, arg, opName, if (a == b) a else null) ?: continue
                    val (yes, phis0) = verdict
                    val no = if (a == b) a else if (yes == a) b else a
                    val predicate = Expr.Apply(
                        "java.time.LocalDate", opName, "(Ljava/time/chrono/ChronoLocalDate;)Z",
                        listOf(operandExpr(recv, scope), operandExpr(arg, scope)), 1
                    )
                    val phis = HashMap(phis0)
                    tester.valueResult?.let { (p, tv, fv) ->
                        phis[p] = Expr.Select(predicate, Expr.Const(SsaBuilder.truncate(tv, p.width), p.width), Expr.Const(SsaBuilder.truncate(fv, p.width), p.width), p.width)
                    }
                    if (debug) Logger.INFO("pure-region 0x${h.toString(16)} blocks=${region.map { it.toString(16) }} yes=0x${yes.toString(16)} no=0x${no.toString(16)} $predicate value=${tester.valueResult}")
                    val candidate = Region(h, region, yes, no, predicate, phis)
                    if (!canApply(f, candidate)) {
                        if (debug) Logger.INFO("pure-region 0x${h.toString(16)} rejected in verify: live-out region phi")
                        return null
                    }
                    return candidate
                }
            }
        }
        return null
    }

    private class ByteChunk(val relOff: Int, val bytes: ByteArray)

    private sealed interface ExitRootResult {
        data object Cycle : ExitRootResult
        data object Failed : ExitRootResult
        data class Resolved(val expr: Expr) : ExitRootResult
    }

    private fun verifyReturnTail(h: Long, baseRegion: Set<Long>, rt: ReturnTail): Region? {
        val fullRegion = baseRegion + rt.tailBlock
        val scope = Scope(h, fullRegion, returnTail = rt)
        val (leaves, consts) = scope.collect(emptyList()) ?: return null
        if (leaves.size != 1) return null
        val literals = consts.mapNotNull { c ->
            val off = c - BASE
            (if (off > 0) binary.getInstanceFromHeap(off)?.value as? StringInstanceInfo else null)?.let { Operand.Literal(c, it.value) }
        }.distinct()
        val layout = stringLayout(literals) ?: return null
        val recv = Operand.Input(leaves.single())
        var matchedPredicate: Expr.Apply? = null
        var matchedReturnValues: Pair<Long, Long>? = null
        val blankTester = Tester(scope, fullRegion, layout, emptyList(), emptyMap())
        if (blankTester.isBlankHypothesis(recv, valueExit = null, returnTail = rt) != null && blankTester.returnValues != null) {
            matchedPredicate = Expr.Apply("java.lang.String", "isBlank", "()Z", listOf(operandExpr(recv, scope)), 1)
            matchedReturnValues = blankTester.returnValues
        } else {
            for (prefix in candidateStartsWithPrefixes(h, fullRegion, scope, literals, consts)) {
                val swTester = Tester(scope, fullRegion, layout, emptyList(), emptyMap())
                if (swTester.startsWithHypothesis(recv, prefix, valueExit = null, returnTail = rt) != null && swTester.returnValues != null) {
                    val litExpr = Expr.Apply("java.lang.String", "literal", prefix, emptyList(), 8)
                    matchedPredicate = Expr.Apply("java.lang.String", "startsWith", "(Ljava/lang/String;)Z", listOf(operandExpr(recv, scope), litExpr), 1)
                    matchedReturnValues = swTester.returnValues
                    break
                }
            }
        }
        val predicate = matchedPredicate ?: return null
        val (tv, fv) = matchedReturnValues ?: return null
        val retExpr = Expr.Select(predicate, Expr.Const(tv, 4), Expr.Const(fv, 4), 4)
        val dropBlocks = if (rt.tailBlock == rt.retBlock) baseRegion else fullRegion
        val candidate = Region(h, dropBlocks, rt.retBlock, rt.retBlock, predicate, emptyMap(), returnReplacement = rt.retBlock to retExpr)
        if (!canApply(f, candidate)) {
            if (debug) Logger.INFO("pure-region 0x${h.toString(16)} return-tail rejected: live-out region phi")
            return null
        }
        if (debug) Logger.INFO("pure-region 0x${h.toString(16)} return-tail blocks=${dropBlocks.map { it.toString(16) }} ret=0x${rt.retBlock.toString(16)} $predicate tv=$tv fv=$fv")
        return candidate
    }

    /**
     * Extracts candidate non-empty constant prefix strings for `String.startsWith` verification by scanning:
     * 1. String literals and heap `byte[]` constants referenced in the region, and
     * 2. Immediate/heap-constant byte/char/chunk comparisons (`CMP`/`XOR`/`SUB`) against loads from
     *    `byte[]` data starting at offset `+8` along control-flow paths through the region.
     * Every candidate is strictly execution-verified by `Tester.startsWithHypothesis`.
     */
    private fun candidateStartsWithPrefixes(
        h: Long,
        region: Set<Long>,
        scope: Scope,
        literals: List<Operand.Literal>,
        consts: Set<Long>,
    ): List<String> {
        val rawCandidates = LinkedHashSet<String>()
        for (l in literals) if (l.text.isNotEmpty()) rawCandidates.add(l.text)
        for (c in consts) {
            val off = c - BASE
            if (off <= 0L || off >= binary.getHeapEndOffset()) continue
            val cls = try { binary.heapObjectClassName(off) } catch (_: Throwable) { null }
            if (cls == "[B") {
                val len = try { binary.readIntFromHeap(off + 4L) } catch (_: Throwable) { -1 }
                if (len in 1..128) {
                    val data = try { binary.readHeapBytes(off + 8L, len) } catch (_: Throwable) { null }
                    if (data != null) {
                        rawCandidates.add(String(CharArray(len) { (data[it].toInt() and 0xff).toChar() }))
                        if (len >= 2 && len % 2 == 0) {
                            rawCandidates.add(String(CharArray(len / 2) { i ->
                                ((data[2 * i].toInt() and 0xff) or ((data[2 * i + 1].toInt() and 0xff) shl 8)).toChar()
                            }))
                        }
                    }
                }
            }
        }

        fun unwrapLoad(e: Expr): Pair<Expr.Load, Int>? {
            var cur = e
            var effW = e.width
            var hops = 0
            while (hops++ < 16) {
                cur = when (val cx = cur) {
                    is Expr.Use -> cx.value.def ?: return null
                    is Expr.Trunc -> { effW = minOf(effW, cx.width); cx.a }
                    is Expr.Ext -> cx.a
                    is Expr.Load -> {
                        val w = minOf(effW, cx.width)
                        return if (w in setOf(1, 2, 4, 8)) cx to w else null
                    }
                    else -> return null
                }
            }
            return null
        }

        fun unwrapConst(e: Expr): Long? {
            var cur = e
            var hops = 0
            while (hops++ < 16) {
                cur = when (val cx = cur) {
                    is Expr.Const -> return cx.value
                    is Expr.Use -> cx.value.def ?: return null
                    is Expr.Ext -> cx.a
                    is Expr.Trunc -> {
                        val v = unwrapConst(cx.a) ?: return null
                        return v and mask(cx.width)
                    }
                    is Expr.Load -> {
                        if (cx.width !in setOf(1, 2, 4, 8)) return null
                        val addr = scope.linear(cx.address) ?: return null
                        val off = addr - BASE
                        if (off <= 0L || off + cx.width > binary.getHeapEndOffset()) return null
                        val bytes = try { binary.readHeapBytes(off, cx.width) } catch (_: Throwable) { return null }
                        return le(bytes, 0, cx.width)
                    }
                    else -> return null
                }
            }
            return null
        }

        fun extractLoadRelOff(addr: Expr): Int? {
            var constSum = 0L
            var hasNonConst = false
            val seen = HashSet<SsaValue>()
            fun collect(e: Expr, depth: Int) {
                if (depth > 16) return
                when (e) {
                    is Expr.Const -> constSum += e.value
                    is Expr.Use -> {
                        val d = e.value.def
                        if (d != null && seen.add(e.value)) {
                            when (d) {
                                is Expr.Binary -> if (d.op == BinOp.ADD) { collect(d.a, depth + 1); collect(d.b, depth + 1) } else hasNonConst = true
                                is Expr.Use, is Expr.Const -> collect(d, depth + 1)
                                else -> hasNonConst = true
                            }
                            seen.remove(e.value)
                        } else hasNonConst = true
                    }
                    is Expr.Binary -> if (e.op == BinOp.ADD) {
                        collect(e.a, depth + 1); collect(e.b, depth + 1)
                    } else hasNonConst = true
                    else -> hasNonConst = true
                }
            }
            collect(addr, 0)
            if (!hasNonConst || constSum < 8L || constSum > 256L) return null
            return (constSum - 8L).toInt()
        }

        fun extractChunksFromExpr(root: Expr, out: MutableList<ByteChunk>) {
            val visited = HashSet<SsaValue>()
            fun tryPair(a: Expr, b: Expr) {
                val pair = unwrapLoad(a)?.let { l -> unwrapConst(b)?.let { c -> l to c } }
                    ?: unwrapLoad(b)?.let { l -> unwrapConst(a)?.let { c -> l to c } }
                    ?: return
                val (loadInfo, constVal) = pair
                val (load, w) = loadInfo
                val relOff = extractLoadRelOff(load.address) ?: return
                val bytes = ByteArray(w) { i -> ((constVal ushr (8 * i)) and 0xffL).toByte() }
                out.add(ByteChunk(relOff, bytes))
            }
            fun scan(e: Expr, depth: Int) {
                if (depth > 24) return
                when (e) {
                    is Expr.Flags -> {
                        if (e.kind == FlagKind.CMP) tryPair(e.a, e.b)
                        scan(e.a, depth + 1); scan(e.b, depth + 1)
                    }
                    is Expr.Binary -> {
                        if (e.op == BinOp.XOR || e.op == BinOp.SUB) tryPair(e.a, e.b)
                        scan(e.a, depth + 1); scan(e.b, depth + 1)
                    }
                    is Expr.Cond -> scan(e.flags, depth + 1)
                    is Expr.BoolToInt -> scan(e.cond, depth + 1)
                    is Expr.Select -> { scan(e.cond, depth + 1); scan(e.yes, depth + 1); scan(e.no, depth + 1) }
                    is Expr.Unary -> scan(e.a, depth + 1)
                    is Expr.Trunc -> scan(e.a, depth + 1)
                    is Expr.Ext -> scan(e.a, depth + 1)
                    is Expr.Insert -> { scan(e.a, depth + 1); scan(e.b, depth + 1) }
                    is Expr.Use -> if (visited.add(e.value)) {
                        e.value.def?.let { scan(it, depth + 1) }
                    }
                    else -> {}
                }
            }
            scan(root, 0)
        }

        val chunksByBlock = HashMap<Long, List<ByteChunk>>()
        (f.blocks.getValue(h).stmts.lastOrNull() as? Stmt.Branch)?.let { br ->
            val list = ArrayList<ByteChunk>()
            extractChunksFromExpr(br.cond, list)
            if (list.isNotEmpty()) chunksByBlock[h] = list
        }
        val scanBlocks = LinkedHashSet<Long>().apply {
            addAll(region)
            scope.returnTail?.let { add(it.retBlock) }
        }
        for (b in scanBlocks) {
            val blk = f.blocks[b] ?: continue
            val list = ArrayList<ByteChunk>()
            for (st in blk.stmts) when (st) {
                is Stmt.Assign -> if (!isCallClobber(st) && st.value in scope.activeValues) {
                    st.value.def?.let { extractChunksFromExpr(it, list) }
                }
                is Stmt.Branch -> extractChunksFromExpr(st.cond, list)
                else -> {}
            }
            if (scope.returnTail != null && b == scope.returnTail.retBlock) {
                extractChunksFromExpr(scope.returnTail.retExpr, list)
            }
            if (list.isNotEmpty()) chunksByBlock[b] = list
        }

        if (chunksByBlock.isNotEmpty()) {
            // Compute which blocks in `region + h` can reach at least one chunk-bearing block.
            val canReachChunk = HashSet<Long>(chunksByBlock.keys)
            var changed = true
            while (changed) {
                changed = false
                for (b in region + h) {
                    if (b in canReachChunk) continue
                    if (succ(b).any { it in region && it in canReachChunk }) {
                        canReachChunk.add(b)
                        changed = true
                    }
                }
            }
            fun emitFromByteMap(map: Map<Int, Byte>) {
                var len = 0
                while (map.containsKey(len) && len < 128) len++
                if (len == 0) return
                rawCandidates.add(String(CharArray(len) { (map.getValue(it).toInt() and 0xff).toChar() }))
                if (len >= 2 && len % 2 == 0) {
                    rawCandidates.add(String(CharArray(len / 2) { i ->
                        ((map.getValue(2 * i).toInt() and 0xff) or ((map.getValue(2 * i + 1).toInt() and 0xff) shl 8)).toChar()
                    }))
                }
            }
            var pathsExplored = 0
            fun dfs(b: Long, pathVisited: MutableSet<Long>, byteMap: Map<Int, Byte>) {
                if (pathsExplored >= 128) return
                val nextMap = if (b in chunksByBlock) {
                    val m = HashMap(byteMap)
                    var conflict = false
                    for (ch in chunksByBlock.getValue(b)) {
                        for (i in ch.bytes.indices) {
                            val idx = ch.relOff + i
                            val prev = m[idx]
                            if (prev != null && prev != ch.bytes[i]) {
                                conflict = true
                                break
                            }
                            m[idx] = ch.bytes[i]
                        }
                        if (conflict) break
                    }
                    if (conflict) {
                        emitFromByteMap(byteMap)
                        pathsExplored++
                        return
                    }
                    m
                } else byteMap
                val nexts = succ(b).filter { it in region && it !in pathVisited && it in canReachChunk }
                if (nexts.isEmpty()) {
                    emitFromByteMap(nextMap)
                    pathsExplored++
                    return
                }
                pathVisited.add(b)
                for (nx in nexts) dfs(nx, pathVisited, nextMap)
                pathVisited.remove(b)
            }
            dfs(h, HashSet(), emptyMap())
        }

        // Prioritize candidates without NUL characters (e.g. decoded UTF-16 before raw UTF-16 bytes) and longest first.
        return rawCandidates
            .filter { it.isNotEmpty() }
            .sortedWith(compareBy<String> { '\u0000' in it }.thenByDescending { it.length })
            .take(32)
    }

    private fun isCompressedInput(o: Operand): Boolean {
        val sv = (o as? Operand.Input)?.key as? SsaValue ?: return false
        if (sv.width == 4) return true
        val d = sv.def
        return (d is Expr.Load && d.width == 4) || (d is Expr.Ext && !d.signed && (d.a as? Expr.Load)?.width == 4)
    }

    private fun operandExpr(o: Operand, scope: Scope): Expr = when (o) {
        is Operand.Literal -> Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const(o.address - BASE, 8), 8)
        is Operand.Input -> when (val k = o.key) {
            is SsaValue -> if (isCompressedInput(o)) {
                val wide = if (k.width == 8) Expr.Use(k) else Expr.Ext(Expr.Use(k), signed = false, width = 8)
                Expr.Binary(
                    BinOp.ADD,
                    Expr.Entry(abi.heapBaseLoc, 8),
                    Expr.Binary(BinOp.MUL, wide, Expr.Const(8, 8), 8),
                    8
                )
            } else Expr.Use(k)
            else -> k as Expr
        }
    }

    /** String 的对象布局，从镜像里的字符串常量读出并核对：value 压缩引用在 +4、coder 在 +12，数组长度在 +4、数据在 +8 */
    private class StringLayout(val header: ByteArray, val arrayHeader: ByteArray)

    private fun stringLayout(literals: List<Operand.Literal>): StringLayout? {
        val sample = literals.firstOrNull() ?: anyLiteral() ?: return null
        val off = sample.address - BASE
        return try {
            val obj = binary.readHeapBytes(off, 16)
            val array = (le(obj, 4, 4) and 0xffffffffL) * 8
            val coder = obj[12].toInt()
            val arr = binary.readHeapBytes(array, 8)
            val length = le(arr, 4, 4).toInt()
            val ok = coder == 0 && length == sample.text.length || coder == 1 && length == sample.text.length * 2
            if (!ok || literals.any { l -> !consistent(l) }) null else StringLayout(obj, arr)
        } catch (t: Throwable) { null }
    }

    private fun consistent(l: Operand.Literal): Boolean = try {
        val obj = binary.readHeapBytes(l.address - BASE, 16)
        val arr = binary.readHeapBytes((le(obj, 4, 4) and 0xffffffffL) * 8, 8)
        val length = le(arr, 4, 4).toInt(); val coder = obj[12].toInt()
        coder == 0 && length == l.text.length || coder == 1 && length == l.text.length * 2
    } catch (t: Throwable) { false }

    private val anyLiteralMemo by lazy {
        var found: Operand.Literal? = null
        for (v in f.values) {
            val d = v.def ?: continue
            SsaBuilder.rewrite(d) { n ->
                if (found == null && n is Expr.Binary && n.op == BinOp.ADD && n.a == Expr.Entry(abi.heapBaseLoc, 8) && n.b is Expr.Const) {
                    val off = (n.b as Expr.Const).value
                    if (off > 0L && off % 8L == 0L && off < binary.getHeapEndOffset() &&
                        (try { binary.heapObjectClassName(off) } catch (_: Throwable) { null }) == "java.lang.String"
                    ) {
                        (try { binary.getInstanceFromHeap(off)?.value } catch (_: Throwable) { null } as? StringInstanceInfo)
                            ?.let { found = Operand.Literal(BASE + off, it.value) }
                    }
                }
                null
            }
            if (found != null) break
        }
        if (found == null) {
            val h = Hubs.of(binary).hub("java.lang.String") ?: Hubs.of(binary).hub("java.lang.Object")
            if (h != null) {
                val raw = try { binary.readIntFromHeap(h.offset + binary.getHubNamePtrOffset()) } catch (_: Throwable) { 0 }
                val off = (raw.toLong() and 0xffffffffL) * 8L
                if (off > 0L) {
                    (try { binary.getInstanceFromHeap(off)?.value as? StringInstanceInfo } catch (_: Throwable) { null })
                        ?.let { found = Operand.Literal(BASE + off, it.value) }
                }
            }
        }
        found
    }
    private fun anyLiteral() = anyLiteralMemo

    /** 一次核验：给定谓词，对所有测试输入执行区域，出口必须与谓词结果一一对应 */
    private inner class Tester(val scope: Scope, val region: Set<Long>, val layout: StringLayout, val exits: List<Pair<Long, Long>>, val retAlias: Map<Long, Long> = emptyMap()) {

        /** 通过时返回(真出口, 出口 phi 的统一输入) */
        /** valueExit 不为空时是值区域：所有情形都从这个出口出去，返回(结果 phi, 相等时的值, 不等时的值) */
        var valueResult: Triple<SsaValue, Long, Long>? = null
        var returnValues: Pair<Long, Long>? = null

        fun isBlankHypothesis(recv: Operand.Input, valueExit: Long? = null, returnTail: ReturnTail? = null): Pair<Long, Map<SsaValue, Expr>>? {
            val tests = listOf(
                "", " ", "a", "\u2000 ",
                "   ", "\t", "\n", "\r", "\t\n\r ",
                "\u000b\u000c\u001c\u001d\u001e\u001f",
                "\u2000", "\u2000\u2001\u3000\t",
                "  x  ", "a ", " a",
                "\u0000", "\u0001", "\u00a0", " \u00a0 ",
                "\u4e2d", "  \u4e2d  ", "\u2000\u4e2d",
                "\u2007", "\u202f", "\uD83D\uDE00"
            )
            val mem = Memory()
            fun encode(addr: Long): Long = if (isCompressedInput(recv)) (addr - BASE) ushr 3 else addr
            fun nullVal(): Long = if (isCompressedInput(recv)) 0L else BASE
            var yes: Long? = null; var no: Long? = null
            val seen = HashMap<SsaValue, MutableSet<Long>>()
            val seenTrue = HashMap<SsaValue, MutableSet<Long>>()
            val seenFalse = HashMap<SsaValue, MutableSet<Long>>()
            val seenRetTrue = HashSet<Long>()
            val seenRetFalse = HashSet<Long>()
            for (s in tests) {
                val expect = s.codePoints().allMatch { Character.isWhitespace(it) }
                val addr = encode(mem.string(s, layout))
                val limit = maxOf(256, s.length * 32 + 256)
                val out = try { Interpreter(scope, region, mem, mapOf(recv.key to addr), limit, retAlias).run() } catch (_: Unmodeled) { return null }
                out ?: return null
                if (returnTail != null) {
                    val rv = out.returnVal ?: return null
                    if (rv != 0L && rv != 1L) return null
                    if (expect) seenRetTrue.add(rv) else seenRetFalse.add(rv)
                    if (seenRetTrue.size > 1 || seenRetFalse.size > 1) return null
                    if (seenRetTrue.isNotEmpty() && seenRetFalse.isNotEmpty() && seenRetTrue == seenRetFalse) return null
                    continue
                }
                val target = out.target
                if (valueExit != null) {
                    if (target != valueExit) return null
                    for ((p, v) in out.phis) (if (expect) seenTrue else seenFalse).getOrPut(p) { HashSet() }.add(v)
                    continue
                }
                if (expect) { if (yes == null) yes = target else if (yes != target) return null }
                else { if (no == null) no = target else if (no != target) return null }
                if (yes != null && no != null && yes == no) return null
                for ((p, v) in out.phis) seen.getOrPut(p) { HashSet() }.add(v)
            }
            // null receiver must fault (NullPointerException)
            val nullOut = try { Interpreter(scope, region, mem, mapOf(recv.key to nullVal()), 256, retAlias).run() } catch (_: Unmodeled) { return null }
            if (nullOut != null) return null
            if (returnTail != null) {
                val tv = seenRetTrue.singleOrNull() ?: return null
                val fv = seenRetFalse.singleOrNull() ?: return null
                if (tv == fv) return null
                returnValues = tv to fv
                return returnTail.retBlock to emptyMap()
            }
            if (valueExit != null) {
                val result = f.blocks.getValue(valueExit).phis.filter { p ->
                    val t = seenTrue[p]?.singleOrNull(); val u = seenFalse[p]?.singleOrNull()
                    t != null && u != null && t != u
                }.singleOrNull() ?: return null
                valueResult = Triple(result, seenTrue.getValue(result).single(), seenFalse.getValue(result).single())
                for ((p, v) in seenTrue) seen.getOrPut(p) { HashSet() }.addAll(v)
                for ((p, v) in seenFalse) seen.getOrPut(p) { HashSet() }.addAll(v)
                yes = valueExit; no = valueExit
            }
            val y = yes ?: return null; val n = no ?: return null
            if (y == n && valueExit == null) return null
            return y to buildExitPhis(y, n, seen)
        }

        fun startsWithHypothesis(recv: Operand.Input, prefix: String, valueExit: Long? = null, returnTail: ReturnTail? = null): Pair<Long, Map<SsaValue, Expr>>? {
            if (prefix.isEmpty()) return null
            fun flipChar(c: Char): Char = when {
                c.code < 0x7f && c != 'Z' -> (c.code + 1).toChar()
                c == 'Z' -> 'Y'
                else -> (c.code xor 1).toChar()
            }
            val tests = LinkedHashSet<String>()
            // Quick-reject probes first
            tests.add("")
            tests.add(prefix)
            tests.add(prefix + "X")
            tests.add(prefix.dropLast(1))
            tests.add(flipChar(prefix[0]) + prefix.substring(1))
            // All shorter prefixes
            for (k in 0 until prefix.length) tests.add(prefix.substring(0, k))
            // Longer Latin1 & UTF-16 suffixes (positive cases)
            tests.add(prefix + "abcdef")
            tests.add(prefix + "\u4e2d")
            tests.add(prefix + "\u0100")
            tests.add(prefix + "\uD83D\uDE00")
            // Mismatch at every index in both Latin1 and UTF-16
            for (i in 0 until prefix.length) {
                val c = prefix[i]
                val flipped = flipChar(c)
                val head = prefix.substring(0, i)
                val tail = prefix.substring(i + 1)
                tests.add(head + flipped + tail)
                tests.add(head + flipped + tail + "X")
                if (c in 'A'..'Z' || c in 'a'..'z') {
                    tests.add(head + (c.code xor 0x20).toChar() + tail)
                }
                tests.add(head + flipped + tail + "\u0100")
                tests.add(head + '\u0100' + tail)
                if (c.code < 0x100) {
                    tests.add(head + (c.code or 0x0100).toChar() + tail)
                }
            }
            // Non-prefix occurrences (distinguish startsWith from contains/endsWith)
            tests.add("X" + prefix)
            tests.add("X" + prefix + "Y")
            tests.add("\u0100" + prefix)
            // Same raw bytes as Latin1 prefix with UTF-16 coder (distinguish coder checks)
            if (prefix.length >= 2 && prefix.length % 2 == 0 && prefix.all { it.code < 256 }) {
                val u = String(CharArray(prefix.length / 2) { i ->
                    (prefix[2 * i].code or (prefix[2 * i + 1].code shl 8)).toChar()
                })
                if (u.any { it.code > 0xff }) tests.add(u)
            }
            val mem = Memory()
            fun encode(addr: Long): Long = if (isCompressedInput(recv)) (addr - BASE) ushr 3 else addr
            fun nullVal(): Long = if (isCompressedInput(recv)) 0L else BASE
            var yes: Long? = null; var no: Long? = null
            val seen = HashMap<SsaValue, MutableSet<Long>>()
            val seenTrue = HashMap<SsaValue, MutableSet<Long>>()
            val seenFalse = HashMap<SsaValue, MutableSet<Long>>()
            val seenRetTrue = HashSet<Long>()
            val seenRetFalse = HashSet<Long>()
            for (s in tests) {
                val expect = s.startsWith(prefix)
                val addr = encode(mem.string(s, layout))
                val limit = maxOf(256, s.length * 32 + 256)
                val out = try { Interpreter(scope, region, mem, mapOf(recv.key to addr), limit, retAlias).run() } catch (_: Unmodeled) { return null }
                out ?: return null
                if (returnTail != null) {
                    val rv = out.returnVal ?: return null
                    if (rv != 0L && rv != 1L) return null
                    if (expect) seenRetTrue.add(rv) else seenRetFalse.add(rv)
                    if (seenRetTrue.size > 1 || seenRetFalse.size > 1) return null
                    if (seenRetTrue.isNotEmpty() && seenRetFalse.isNotEmpty() && seenRetTrue == seenRetFalse) return null
                    continue
                }
                val target = out.target
                if (valueExit != null) {
                    if (target != valueExit) return null
                    for ((p, v) in out.phis) (if (expect) seenTrue else seenFalse).getOrPut(p) { HashSet() }.add(v)
                    continue
                }
                if (expect) { if (yes == null) yes = target else if (yes != target) return null }
                else { if (no == null) no = target else if (no != target) return null }
                if (yes != null && no != null && yes == no) return null
                for ((p, v) in out.phis) seen.getOrPut(p) { HashSet() }.add(v)
            }
            // null receiver must fault (NullPointerException)
            val nullOut = try { Interpreter(scope, region, mem, mapOf(recv.key to nullVal()), 256, retAlias).run() } catch (_: Unmodeled) { return null }
            if (nullOut != null) return null
            if (returnTail != null) {
                val tv = seenRetTrue.singleOrNull() ?: return null
                val fv = seenRetFalse.singleOrNull() ?: return null
                if (tv == fv) return null
                returnValues = tv to fv
                return returnTail.retBlock to emptyMap()
            }
            if (valueExit != null) {
                val result = f.blocks.getValue(valueExit).phis.filter { p ->
                    val t = seenTrue[p]?.singleOrNull(); val u = seenFalse[p]?.singleOrNull()
                    t != null && u != null && t != u
                }.singleOrNull() ?: return null
                valueResult = Triple(result, seenTrue.getValue(result).single(), seenFalse.getValue(result).single())
                for ((p, v) in seenTrue) seen.getOrPut(p) { HashSet() }.addAll(v)
                for ((p, v) in seenFalse) seen.getOrPut(p) { HashSet() }.addAll(v)
                yes = valueExit; no = valueExit
            }
            val y = yes ?: return null; val n = no ?: return null
            if (y == n && valueExit == null) return null
            return y to buildExitPhis(y, n, seen)
        }

        fun equalsHypothesis(recv: Operand, arg: Operand, valueExit: Long? = null, ignoreCase: Boolean = false): Pair<Long, Map<SsaValue, Expr>>? {
            val texts = pool(listOf(recv, arg).filterIsInstance<Operand.Literal>().map { it.text })
            fun cmp(a: String, b: String): Boolean = if (ignoreCase) a.equals(b, ignoreCase = true) else a == b
            data class Case(val bind: Map<Any, Long>, val expect: Boolean?, val stepLimit: Int, val argNull: Boolean = false)   // expect null：应当出错(空接收者)
            fun limitFor(aLen: Int, bLen: Int): Int = minOf(20000, maxOf(256, maxOf(aLen, bLen) * 32 + 256))
            val cases = ArrayList<Case>()
            val mem = Memory()
            fun encode(o: Operand, addr: Long): Long = if (isCompressedInput(o)) (addr - BASE) ushr 3 else addr
            fun nullVal(o: Operand): Long = if (isCompressedInput(o)) 0L else BASE
            fun value(o: Operand, s: String?): Long = when (o) {
                is Operand.Literal -> o.address
                is Operand.Input -> if (s == null) nullVal(o) else encode(o, mem.string(s, layout))
            }
            val inputs = listOf(recv, arg).filterIsInstance<Operand.Input>()
            val recvText = (recv as? Operand.Literal)?.text; val argText = (arg as? Operand.Literal)?.text
            if (inputs.size == 1) {
                val input = inputs.single()
                val other = if (recv is Operand.Literal) recv else arg as Operand.Literal
                for (s in texts) cases.add(Case(mapOf(input.key to value(input, s)), cmp(s, other.text), limitFor(s.length, other.text.length)))
                // 同一个对象
                cases.add(Case(mapOf(input.key to encode(input, other.address)), true, limitFor(other.text.length, other.text.length)))
                // 空
                cases.add(Case(mapOf(input.key to nullVal(input)), if (input == recv) null else false, 256, argNull = input != recv))
            } else {
                val (ri, ai) = recv as Operand.Input to arg as Operand.Input
                // Quick-reject on 4 cheap probe pairs before allocating the full `texts x texts` matrix
                // (avoids allocating thousands of simulated heap strings on non-matching candidate regions).
                val quickPairs = listOf("" to "", "a" to "a", "a" to "A", "a" to "b")
                val qMem = Memory()
                val qR = quickPairs.map { it.first }.distinct().associateWith { encode(ri, qMem.string(it, layout)) }
                val qA = quickPairs.map { it.second }.distinct().associateWith { encode(ai, qMem.string(it, layout)) }
                var qYes: Long? = null; var qNo: Long? = null
                for ((qx, qy) in quickPairs) {
                    val qOut = try { Interpreter(scope, region, qMem, mapOf(ri.key to qR.getValue(qx), ai.key to qA.getValue(qy)), limitFor(qx.length, qy.length), retAlias).run() } catch (_: Unmodeled) { return null }
                    if (qOut == null) return null
                    if (valueExit != null) {
                        if (qOut.target != valueExit) return null
                    } else if (cmp(qx, qy)) {
                        if (qYes == null) qYes = qOut.target else if (qYes != qOut.target) return null
                    } else {
                        if (qNo == null) qNo = qOut.target else if (qNo != qOut.target) return null
                    }
                }
                if (valueExit == null && qYes != null && qNo != null && qYes == qNo) return null
                // Pre-allocate each distinct test string once per operand (O(|texts|) instead of O(|texts|^2)).
                val rAddrs = texts.associateWith { encode(ri, mem.string(it, layout)) }
                val aAddrs = texts.associateWith { encode(ai, mem.string(it, layout)) }
                for (x in texts) for (y in texts) cases.add(Case(mapOf(ri.key to rAddrs.getValue(x), ai.key to aAddrs.getValue(y)), cmp(x, y), limitFor(x.length, y.length)))
                for (x in texts) { val addr = mem.string(x, layout); cases.add(Case(mapOf(ri.key to encode(ri, addr), ai.key to encode(ai, addr)), true, limitFor(x.length, x.length))) }
                for (x in texts) cases.add(Case(mapOf(ri.key to rAddrs.getValue(x), ai.key to nullVal(ai)), false, limitFor(x.length, 0), argNull = true))
                for (y in texts) cases.add(Case(mapOf(ri.key to nullVal(ri), ai.key to aAddrs.getValue(y)), null, limitFor(0, y.length)))
            }
            if (recvText != null && argText != null) return null
            // Check whether `arg` is already dominated by a null check before `scope.head` (e.g. `if (name == null)`
            // hoisted out of a loop before `compName.equalsIgnoreCase(name)`).
            val argPreNullGuarded: Boolean by lazy {
                val ak = (arg as? Operand.Input)?.key ?: return@lazy false
                var cur = f.blocks[scope.head]?.idom
                var hops = 0
                var guarded = false
                while (cur != null && hops++ < 32 && !guarded) {
                    val b0 = f.blocks[cur] ?: break
                    val br = b0.stmts.lastOrNull() as? Stmt.Branch
                    if (br != null) {
                        var mentionsArg = false
                        var mentionsNull = false
                        val condRoot: Expr = (br.cond as? Expr.Cond)?.let { c ->
                            var fx: Expr = c.flags
                            while (fx is Expr.Use) fx = fx.value.def ?: break
                            fx
                        } ?: br.cond
                        val visited = HashSet<SsaValue>()
                        fun scanCond(e: Expr, depth: Int) {
                            if (depth > 8) return
                            SsaBuilder.rewrite(e) { n ->
                                when (n) {
                                    is Expr.Use -> {
                                        if (n.value == ak || scope.canon(n.value) == Canon.Leaf(ak)) mentionsArg = true
                                        else if (visited.add(n.value)) {
                                            n.value.def?.let { scanCond(it, depth + 1) }
                                            if (n.value.isPhi) n.value.phiInputs?.values?.forEach { scanCond(it, depth + 1) }
                                        }
                                    }
                                    is Expr.Entry -> if (n == ak) mentionsArg = true else if (n.loc == abi.heapBaseLoc) mentionsNull = true
                                    is Expr.Const -> if (n.value == 0L) mentionsNull = true
                                    is Expr.Flags -> if (n.kind == FlagKind.TEST) mentionsNull = true
                                    else -> {}
                                }
                                null
                            }
                        }
                        scanCond(condRoot, 0)
                        if (mentionsArg && mentionsNull) guarded = true
                    }
                    val up = b0.idom
                    if (up == cur) break
                    cur = up
                }
                guarded
            }
            var yes: Long? = null; var no: Long? = null
            val seen = HashMap<SsaValue, MutableSet<Long>>()
            val seenTrue = HashMap<SsaValue, MutableSet<Long>>(); val seenFalse = HashMap<SsaValue, MutableSet<Long>>()
            for (c in cases) {
                val out = try { Interpreter(scope, region, mem, c.bind, c.stepLimit, retAlias).run() } catch (u: Unmodeled) {
                    if (debug) Logger.INFO("pure-region 0x${scope.head.toString(16)} $recv.equals($arg) unmodeled: ${u.message}"); return null }
                fun fail(why: String): Nothing? { if (debug) Logger.INFO("pure-region 0x${scope.head.toString(16)} $recv.equals($arg) fails: $why case=${c.bind.values.map { mem.describe(it) }}"); return null }
                if (c.expect == null) { if (out != null) return fail("no fault, exit ${out.target.toString(16)}"); continue }
                if (out == null && ignoreCase && c.argNull && argPreNullGuarded) continue
                out ?: return fail("fault")
                val target = out.target
                if (valueExit != null) {
                    if (target != valueExit) return fail("value region left at ${target.toString(16)}")
                    for ((p, v) in out.phis) (if (c.expect) seenTrue else seenFalse).getOrPut(p) { HashSet() }.add(v)
                    continue
                }
                if (c.expect) { if (yes == null) yes = target else if (yes != target) return fail("true at ${target.toString(16)}") }
                else { if (no == null) no = target else if (no != target) return fail("false at ${target.toString(16)}") }
                for ((p, v) in out.phis) seen.getOrPut(p) { HashSet() }.add(v)
            }
            if (valueExit != null) {
                // 结果 phi：相等时恒为一个值、不等时恒为另一个值；其余 phi 两种情形下都相同或是纯拷贝
                val result = f.blocks.getValue(valueExit).phis.filter { p ->
                    val t = seenTrue[p]?.singleOrNull(); val u = seenFalse[p]?.singleOrNull()
                    t != null && u != null && t != u
                }.singleOrNull() ?: return null
                valueResult = Triple(result, seenTrue.getValue(result).single(), seenFalse.getValue(result).single())
                for ((p, v) in seenTrue) seen.getOrPut(p) { HashSet() }.addAll(v)
                for ((p, v) in seenFalse) seen.getOrPut(p) { HashSet() }.addAll(v)
                yes = valueExit; no = valueExit
            }
            val y = yes ?: return null; val n = no ?: return null
            if (y == n && valueExit == null) return null
            // 出口 phi：各条出边给的表达式相同就用它，否则用执行时观测到的唯一常量
            return y to buildExitPhis(y, n, seen)
        }

        fun localDateHypothesis(recv: Operand.Input, arg: Operand.Input, opName: String, valueExit: Long? = null): Pair<Long, Map<SsaValue, Expr>>? {
            val pairs = listOf(
                java.time.LocalDate.of(2020, 6, 15) to java.time.LocalDate.of(2020, 6, 15),
                java.time.LocalDate.of(2019, 12, 31) to java.time.LocalDate.of(2020, 1, 1),
                java.time.LocalDate.of(2020, 1, 1) to java.time.LocalDate.of(2019, 12, 31),
                java.time.LocalDate.of(2020, 5, 31) to java.time.LocalDate.of(2020, 6, 1),
                java.time.LocalDate.of(2020, 6, 1) to java.time.LocalDate.of(2020, 5, 31),
                java.time.LocalDate.of(2020, 6, 14) to java.time.LocalDate.of(2020, 6, 15),
                java.time.LocalDate.of(2020, 6, 15) to java.time.LocalDate.of(2020, 6, 14),
                java.time.LocalDate.of(-5, 1, 1) to java.time.LocalDate.of(5, 1, 1),
                java.time.LocalDate.of(5, 1, 1) to java.time.LocalDate.of(-5, 1, 1),
                java.time.LocalDate.of(2000, 2, 29) to java.time.LocalDate.of(2000, 3, 1),
                java.time.LocalDate.of(2000, 3, 1) to java.time.LocalDate.of(2000, 2, 29),
            )
            fun cmp(d1: java.time.LocalDate, d2: java.time.LocalDate): Boolean = when (opName) {
                "isAfter" -> d1.isAfter(d2)
                "isBefore" -> d1.isBefore(d2)
                "isEqual" -> d1.isEqual(d2)
                else -> false
            }
            val mem = Memory()
            fun encode(o: Operand, addr: Long): Long = if (isCompressedInput(o)) (addr - BASE) ushr 3 else addr
            var yes: Long? = null; var no: Long? = null
            val seen = HashMap<SsaValue, MutableSet<Long>>()
            val seenTrue = HashMap<SsaValue, MutableSet<Long>>()
            val seenFalse = HashMap<SsaValue, MutableSet<Long>>()
            val recvFieldsRead = HashSet<Pair<Long, Int>>()
            val argFieldsRead = HashSet<Pair<Long, Int>>()
            for ((idx, pair) in pairs.withIndex()) {
                val (d1, d2) = pair
                val a1: Long; val a2: Long
                if (idx % 2 == 0) {
                    a1 = mem.localDate(d1.year, d1.monthValue, d1.dayOfMonth)
                    a2 = mem.localDate(d2.year, d2.monthValue, d2.dayOfMonth)
                } else {
                    a2 = mem.localDate(d2.year, d2.monthValue, d2.dayOfMonth)
                    a1 = mem.localDate(d1.year, d1.monthValue, d1.dayOfMonth)
                }
                val p1 = encode(recv, a1)
                val p2 = encode(arg, a2)
                mem.recordedReads.clear()
                val out = try { Interpreter(scope, region, mem, mapOf(recv.key to p1, arg.key to p2), 256, retAlias).run() } catch (_: Unmodeled) { return null }
                out ?: return null
                for ((at, w) in mem.recordedReads) {
                    if (at in a1 until a1 + 16L) recvFieldsRead.add((at - a1) to w)
                    if (at in a2 until a2 + 16L) argFieldsRead.add((at - a2) to w)
                }
                val expect = cmp(d1, d2)
                if (valueExit != null) {
                    if (out.target != valueExit) return null
                    for ((p, v) in out.phis) (if (expect) seenTrue else seenFalse).getOrPut(p) { HashSet() }.add(v)
                    continue
                }
                if (expect) { if (yes == null) yes = out.target else if (yes != out.target) return null }
                else { if (no == null) no = out.target else if (no != out.target) return null }
                for ((p, v) in out.phis) seen.getOrPut(p) { HashSet() }.add(v)
            }
            val requiredLocalDateFields = setOf(4L to 4, 8L to 2, 10L to 2)
            if (!recvFieldsRead.containsAll(requiredLocalDateFields) || !argFieldsRead.containsAll(requiredLocalDateFields)) {
                return null
            }
            if (valueExit != null) {
                val result = f.blocks.getValue(valueExit).phis.filter { p ->
                    val t = seenTrue[p]?.singleOrNull(); val u = seenFalse[p]?.singleOrNull()
                    t != null && u != null && t != u
                }.singleOrNull() ?: return null
                valueResult = Triple(result, seenTrue.getValue(result).single(), seenFalse.getValue(result).single())
                for ((p, v) in seenTrue) seen.getOrPut(p) { HashSet() }.addAll(v)
                for ((p, v) in seenFalse) seen.getOrPut(p) { HashSet() }.addAll(v)
                yes = valueExit; no = valueExit
            }
            val y = yes ?: return null; val n = no ?: return null
            if (y == n && valueExit == null) return null
            return y to buildExitPhis(y, n, seen)
        }

        private fun resolveExitExpr(e: Expr, visited: MutableSet<SsaValue>): ExitRootResult {
            var x = e
            while (x is Expr.Use && x.value.block in region) {
                val v = x.value
                if (!visited.add(v)) return ExitRootResult.Cycle
                if (v.isPhi) {
                    val outs = LinkedHashSet<Expr>()
                    for (inp in v.phiInputs?.values.orEmpty()) {
                        when (val r = resolveExitExpr(inp, HashSet(visited))) {
                            ExitRootResult.Cycle -> continue
                            ExitRootResult.Failed -> return ExitRootResult.Failed
                            is ExitRootResult.Resolved -> outs.add(r.expr)
                        }
                    }
                    return when (outs.size) {
                        0 -> ExitRootResult.Cycle
                        1 -> ExitRootResult.Resolved(outs.single())
                        else -> ExitRootResult.Failed
                    }
                }
                val d = v.def ?: return ExitRootResult.Failed
                if (d is Expr.Use || d is Expr.Entry || d is Expr.Const) {
                    x = d
                    continue
                }
                if ((d is Expr.Trunc || d is Expr.Ext) && !references(d)) {
                    return ExitRootResult.Resolved(d)
                }
                return ExitRootResult.Failed
            }
            return if (references(x)) ExitRootResult.Failed else ExitRootResult.Resolved(x)
        }

        private fun buildExitPhis(y: Long, n: Long, seen: Map<SsaValue, Set<Long>>): Map<SsaValue, Expr> {
            val phis = HashMap<SsaValue, Expr>()
            for (t in listOf(y, n).distinct()) for (p in f.blocks.getValue(t).phis) {
                if (p === valueResult?.first) continue
                fun root(e: Expr): Expr = when (val r = resolveExitExpr(e, HashSet())) {
                    is ExitRootResult.Resolved -> r.expr
                    else -> e
                }
                val ins = exits.filter { it.second == t }.mapNotNull { p.phiInputs!![it.first]?.let(::root) }.distinct()
                if (ins.isEmpty()) continue
                val single = ins.singleOrNull()?.takeIf { e -> !references(e) }
                phis[p] = single ?: run {
                    if (p.loc == Loc.Flags) return@run Expr.Unknown("flags across region", p.width)
                    val c = seen[p]?.singleOrNull() ?: return@run Expr.Unknown("differs across region exits", p.width)
                    if (c >= BASE && c - BASE < binary.getHeapEndOffset()) Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const(c - BASE, 8), 8)
                    else Expr.Const(SsaBuilder.truncate(c, p.width), p.width)
                }
            }
            return phis
        }

        private fun references(e: Expr): Boolean {
            var found = false
            SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value.block in region) found = true; null }
            return found
        }
    }

    /** 通用测试串，加上各字面量的变体(改一个字符、长一截、短一截、同字节不同 coder) */
    private fun pool(literals: List<String>): List<String> {
        val out = LinkedHashSet<String>()
        out.addAll(listOf("", "a", "A", "b", "ab", "Ab", "ba", "abc", "ABC", "abcd", "abce", "hello world", "é", "É", "中", "中文", "a中", "A中", "Ā", "ā"))
        val rnd = java.util.Random(20260925)
        for (n in listOf(7, 8, 9, 15, 16, 17, 31, 32, 33, 64)) {
            val s = String(CharArray(n) { 'a' + rnd.nextInt(26) })
            out.add(s); out.add(s.dropLast(1) + (s.last() + 1)); out.add((s.first() + 1) + s.drop(1))
        }
        for (l in literals) {
            out.add(l); out.add(l + "x"); out.add("x" + l); out.add(l.reversed())
            if (l.isNotEmpty()) out.add(l.dropLast(1))
            for (i in l.indices) {
                out.add(l.substring(0, i) + (l[i] + 1) + l.substring(i + 1))
                out.add(l.substring(0, i) + (l[i].code xor 0x20).toChar() + l.substring(i + 1))
            }
            // 字节序列与 LATIN1 的 l 完全相同的 UTF16 串：只有 coder 能区分
            if (l.isNotEmpty() && l.length % 2 == 0 && l.all { it.code < 256 }) {
                val u = String(CharArray(l.length / 2) { i -> (l[2 * i].code or (l[2 * i + 1].code shl 8)).toChar() })
                if (u.any { it.code > 0xff }) out.add(u)
            }
        }
        return out.toList()
    }

    // ---------------------------------------------------------------- 模拟内存与解释器

    private class Unmodeled(message: String) : Exception(message)
    private class Fault : Exception()

    /** 模拟对象放在镜像堆之外(堆基址偏移 BASE + MOCK 起)，读其余地址走镜像堆，都不是则视为访存异常 */
    private inner class Memory {
        val bytes = HashMap<Long, Byte>()
        var next = BASE + MOCK
        val strings = HashMap<String, Long>()

        fun alloc(size: Int): Long { val at = next; next += ((size + 7) / 8 * 8 + 64).toLong(); return at }

        /** 同一内容每次新建对象，身份不同 */
        fun string(s: String, layout: StringLayout): Long {
            val latin = s.all { it.code < 256 }
            val data = if (latin) ByteArray(s.length) { s[it].code.toByte() } else ByteArray(s.length * 2) { i -> (s[i / 2].code shr (8 * (i % 2))).toByte() }
            val arr = alloc(8 + data.size)
            for (i in 0 until 4) bytes[arr + i] = layout.arrayHeader[i]
            put(arr + 4, data.size.toLong(), 4)
            data.forEachIndexed { i, b -> bytes[arr + 8 + i] = b }
            val obj = alloc(16)
            for (i in 0 until 16) bytes[obj + i] = layout.header[i]
            put(obj + 4, (arr - BASE) / 8, 4)
            put(obj + 8, 0, 4)
            bytes[obj + 12] = if (latin) 0 else 1
            bytes[obj + 13] = 0
            texts[obj] = s
            return obj
        }

        fun localDate(y: Int, m: Int, d: Int): Long {
            val obj = alloc(16)
            put(obj, 0L, 4)
            put(obj + 4, y.toLong(), 4)
            put(obj + 8, m.toLong(), 2)
            put(obj + 10, d.toLong(), 2)
            return obj
        }

        val texts = HashMap<Long, String>()
        val recordedReads = ArrayList<Pair<Long, Int>>()
        fun describe(p: Long) = texts[p]?.let { "\"$it\"" } ?: if (p == 0L) "null" else "0x${(p - BASE).toString(16)}"

        private fun put(at: Long, v: Long, w: Int) { for (i in 0 until w) bytes[at + i] = (v shr (8 * i)).toByte() }

        fun read(at: Long, w: Int): Long {
            if (at in BASE until BASE + 64L) throw Fault()
            if (bytes.containsKey(at)) {
                var v = 0L
                for (i in 0 until w) v = v or ((bytes[at + i] ?: throw Fault()).toLong() and 0xff shl (8 * i))
                recordedReads.add(at to w)
                return v
            }
            val off = at - BASE
            if (off <= 0 || off + w > binary.getHeapEndOffset()) throw Fault()
            val data = try { binary.readHeapBytes(off, w) } catch (t: Throwable) { throw Fault() }
            return le(data, 0, w)
        }
    }

    private class Exit(val target: Long, val phis: Map<SsaValue, Long>, val returnVal: Long? = null)

    private inner class Interpreter(val scope: Scope, val region: Set<Long>, val mem: Memory, val bind: Map<Any, Long>, val stepLimit: Int = 20000, val retAlias: Map<Long, Long> = emptyMap()) {
        val env = HashMap<SsaValue, Long>()
        val outside = HashMap<SsaValue, Long>()
        val callResults = java.util.IdentityHashMap<CallSite, Long>()

        /** 返回出口；访存异常返回 null */
        fun run(): Exit? = try { exec() } catch (x: Fault) { null }

        private fun exec(): Exit {
            val head = f.blocks.getValue(scope.head)
            var from = scope.head
            val headBranch = head.stmts.lastOrNull() as? Stmt.Branch
            var at = if (headBranch != null) {
                if (truth(headBranch.cond)) headBranch.taken else headBranch.fallthrough
            } else {
                head.succ.singleOrNull() ?: throw Unmodeled("head without branch")
            }
            var steps = 0
            val activePhisByBlock = scope.blockActivePhis
            val execStmtsByBlock = scope.blockExecStmts
            while (at in region) {
                if (++steps > stepLimit) throw Unmodeled("step limit")
                val phis = activePhisByBlock.getValue(at)
                if (phis.isNotEmpty()) {
                    val phiVals = LongArray(phis.size)
                    for (i in phis.indices) {
                        phiVals[i] = eval(phis[i].phiInputs!![from] ?: throw Unmodeled("phi input"))
                    }
                    for (i in phis.indices) env[phis[i]] = phiVals[i]
                }
                var next: Long? = null
                for ((st, isActive) in execStmtsByBlock.getValue(at)) when (st) {
                    is Stmt.Assign -> if (trace && st.value.loc == Loc.Flags) {
                        Logger.INFO("  trace ${st.value.name}:flags = ${st.value.def}")
                    } else if (isActive) {
                        env[st.value] = eval(st.value.def ?: throw Unmodeled("def"))
                        if (trace) Logger.INFO("  trace ${st.value.name}:${st.value.loc} = ${st.value.def} -> 0x${env[st.value]!!.toString(16)}")
                    } else {
                        try { env[st.value] = eval(st.value.def ?: throw Unmodeled("def")) } catch (_: Unmodeled) {}
                    }
                    is Stmt.Call -> if (isPureArrayEqualsCall(st)) {
                        val targetName = st.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                        when (targetName) {
                            "com.oracle.svm.graal.stubs.SVMIntrinsicStubsGen.arrayRegionEqualsS1S1" -> {
                                val rdi = eval(st.site.env[abi.intArg(0)] ?: throw Unmodeled("eq rdi"))
                                val rsi = eval(st.site.env[abi.intArg(1)] ?: throw Unmodeled("eq rsi"))
                                val rdx = eval(st.site.env[abi.intArg(2)] ?: throw Unmodeled("eq rdx"))
                                val rcx = eval(st.site.env[abi.intArg(3)] ?: throw Unmodeled("eq rcx"))
                                val len = eval(st.site.env[abi.intArg(4)] ?: throw Unmodeled("eq r8")).toInt()
                                if (len < 0 || len > 4096) throw Unmodeled("eq len $len")
                                val p1 = (if (rdi == BASE) 0L else rdi) + rsi
                                val p2 = (if (rdx == BASE) 0L else rdx) + rcx
                                var eq = true
                                for (i in 0 until len) {
                                    if (mem.read(p1 + i, 1) != mem.read(p2 + i, 1)) { eq = false; break }
                                }
                                callResults[st.site] = if (eq) 1L else 0L
                            }
                            "java.lang.StringUTF16.compareToCIImpl" -> {
                                // compareToCIImpl(byte[] value, int toffset, int tlen, byte[] other, int ooffset, int olen)
                                val vArr = eval(st.site.env[abi.intArg(0)] ?: throw Unmodeled("ci rdi"))
                                val tOff = eval(st.site.env[abi.intArg(1)] ?: throw Unmodeled("ci rsi")).toInt()
                                val tLen = eval(st.site.env[abi.intArg(2)] ?: throw Unmodeled("ci rdx")).toInt()
                                val oArr = eval(st.site.env[abi.intArg(3)] ?: throw Unmodeled("ci rcx"))
                                val oOff = eval(st.site.env[abi.intArg(4)] ?: throw Unmodeled("ci r8")).toInt()
                                val oLen = eval(st.site.env[abi.intArg(5)] ?: throw Unmodeled("ci r9")).toInt()
                                if (tOff < 0 || oOff < 0 || tLen < 0 || oLen < 0 || tLen > 4096 || oLen > 4096) throw Unmodeled("ci range")
                                val lim = minOf(tLen, oLen)
                                var diff = tLen - oLen
                                for (k in 0 until lim) {
                                    val c1 = mem.read(vArr + 8L + (tOff + k) * 2L, 2).toInt().toChar()
                                    val c2 = mem.read(oArr + 8L + (oOff + k) * 2L, 2).toInt().toChar()
                                    if (c1 != c2) {
                                        val u1 = Character.toUpperCase(c1); val u2 = Character.toUpperCase(c2)
                                        if (u1 != u2) {
                                            val l1 = Character.toLowerCase(u1); val l2 = Character.toLowerCase(u2)
                                            if (l1 != l2) { diff = l1.code - l2.code; break }
                                        }
                                    }
                                }
                                callResults[st.site] = diff.toLong()
                            }
                            "java.lang.StringUTF16.indexOfNonWhitespace" -> {
                                // indexOfNonWhitespace(byte[] value) — verified against JDK StringUTF16 bytecode
                                val vArr = eval(st.site.env[abi.intArg(0)] ?: throw Unmodeled("iws rdi"))
                                val byteLen = mem.read(vArr + 4L, 4).toInt()
                                if (byteLen < 0 || byteLen > 8192) throw Unmodeled("iws len $byteLen")
                                val charLen = byteLen ushr 1
                                var left = 0
                                while (left < charLen) {
                                    val c1 = mem.read(vArr + 8L + left * 2L, 2).toInt().toChar()
                                    val cp = if (Character.isHighSurrogate(c1) && left + 1 < charLen) {
                                        val c2 = mem.read(vArr + 8L + (left + 1) * 2L, 2).toInt().toChar()
                                        if (Character.isLowSurrogate(c2)) Character.toCodePoint(c1, c2) else c1.code
                                    } else c1.code
                                    if (cp != ' '.code && cp != '\t'.code && !Character.isWhitespace(cp)) break
                                    left += Character.charCount(cp)
                                }
                                callResults[st.site] = left.toLong()
                            }
                            "java.lang.StringLatin1.regionMatchesCI",
                            "java.lang.StringLatin1.regionMatchesCI_UTF16",
                            "java.lang.StringUTF16.regionMatchesCI",
                            "java.lang.StringUTF16.regionMatchesCI_Latin1" -> {
                                // regionMatchesCI*(byte[] value, int toffset, byte[] other, int ooffset, int len)
                                val vArr = eval(st.site.env[abi.intArg(0)] ?: throw Unmodeled("rm rdi"))
                                val tOff = eval(st.site.env[abi.intArg(1)] ?: throw Unmodeled("rm rsi")).toInt()
                                val oArr = eval(st.site.env[abi.intArg(2)] ?: throw Unmodeled("rm rdx"))
                                val oOff = eval(st.site.env[abi.intArg(3)] ?: throw Unmodeled("rm rcx")).toInt()
                                val len = eval(st.site.env[abi.intArg(4)] ?: throw Unmodeled("rm r8")).toInt()
                                if (tOff < 0 || oOff < 0 || len < 0 || len > 4096) throw Unmodeled("rm range")
                                val vUtf16 = targetName.startsWith("java.lang.StringUTF16.")
                                val oUtf16 = targetName == "java.lang.StringUTF16.regionMatchesCI" ||
                                    targetName == "java.lang.StringLatin1.regionMatchesCI_UTF16"
                                var ok = true
                                for (k in 0 until len) {
                                    val c1 = if (vUtf16) mem.read(vArr + 8L + (tOff + k) * 2L, 2).toInt().toChar()
                                        else (mem.read(vArr + 8L + tOff + k, 1).toInt() and 0xff).toChar()
                                    val c2 = if (oUtf16) mem.read(oArr + 8L + (oOff + k) * 2L, 2).toInt().toChar()
                                        else (mem.read(oArr + 8L + oOff + k, 1).toInt() and 0xff).toChar()
                                    if (c1 != c2) {
                                        val u1 = Character.toUpperCase(c1); val u2 = Character.toUpperCase(c2)
                                        if (u1 != u2 && Character.toLowerCase(u1) != Character.toLowerCase(u2)) {
                                            ok = false; break
                                        }
                                    }
                                }
                                callResults[st.site] = if (ok) 1L else 0L
                            }
                            else -> throw Unmodeled("stmt $st")
                        }
                    } else throw Unmodeled("stmt $st")
                    is Stmt.Branch -> { next = if (truth(st.cond)) st.taken else st.fallthrough; if (trace) Logger.INFO("  trace branch ${st.cond} -> ${next!!.toString(16)}") }
                    else -> throw Unmodeled("stmt $st")
                }
                if (scope.returnTail != null && at == scope.returnTail.tailBlock) {
                    val rt = scope.returnTail
                    if (rt.retBlock != rt.tailBlock) {
                        for (st in f.blocks.getValue(rt.retBlock).stmts) {
                            if (st is Stmt.Assign && st.value.loc != Loc.Flags && st.value.width in 1..8) {
                                if (st.value in scope.activeValues) env[st.value] = eval(st.value.def ?: throw Unmodeled("ret def"))
                                else try { env[st.value] = eval(st.value.def ?: throw Unmodeled("ret def")) } catch (_: Unmodeled) {}
                            }
                        }
                    }
                    return Exit(rt.retBlock, emptyMap(), eval(rt.retExpr))
                }
                from = at
                at = next ?: succ(at).singleOrNull() ?: throw Unmodeled("successor")
            }
            if (isImplicitNpeBlock(at)) throw Fault()
            val exitAt = retAlias[at] ?: at
            val phis = HashMap<SsaValue, Long>()
            // 出口 phi 只在能算出来时记录；算不出来的若确实需要，核验时会因缺观测值而放弃
            for (p in f.blocks.getValue(exitAt).phis) if (p.loc != Loc.Flags) p.phiInputs!![from]?.let { e ->
                try { phis[p] = eval(e) } catch (u: Unmodeled) {} }
            return Exit(exitAt, phis)
        }

        fun truth(e: Expr): Boolean = when (e) {
            is Expr.Cond -> cond(e)
            else -> eval(e) != 0L
        }

        private fun flagsOf(e: Expr): Expr.Flags {
            var x = e
            while (x is Expr.Use) x = x.value.def ?: throw Unmodeled("flags phi")
            return x as? Expr.Flags ?: throw Unmodeled("flags $x")
        }

        fun cond(c: Expr.Cond): Boolean {
            val fl = flagsOf(c.flags)
            val w = fl.operandWidth
            val a = eval(fl.a) and mask(w); val b = eval(fl.b) and mask(w)
            val r: Long; val cf: Boolean?; val of: Boolean?
            when (fl.kind) {
                FlagKind.CMP -> {
                    r = (a - b) and mask(w)
                    cf = java.lang.Long.compareUnsigned(a, b) < 0
                    val sa = sext(a, w); val sb = sext(b, w); val d = sa - sb
                    of = if (w == 8) ((sa xor sb) and (sa xor d)) < 0 else d != sext(d and mask(w), w)
                }
                FlagKind.TEST -> { r = a and b; cf = false; of = false }
                FlagKind.RESULT -> { r = a; cf = null; of = null }
                FlagKind.FCMP, FlagKind.ARM_FCMP -> throw Unmodeled("fcmp")
            }
            val zf = r == 0L; val sf = sext(r, w) < 0
            fun need(x: Boolean?) = x ?: throw Unmodeled("flag ${c.cc} on result")
            return when (c.cc) {
                Cc.E -> zf; Cc.NE -> !zf; Cc.S -> sf; Cc.NS -> !sf
                Cc.L -> sf != need(of); Cc.GE -> sf == need(of)
                Cc.LE -> zf || sf != need(of); Cc.G -> !zf && sf == need(of)
                Cc.B -> need(cf); Cc.AE -> !need(cf)
                Cc.BE -> need(cf) || zf; Cc.A -> !need(cf) && !zf
                else -> throw Unmodeled("cc ${c.cc}")
            }
        }

        fun eval(e: Expr): Long {
            if (e.width > 8) throw Unmodeled("wide value")
            val m = mask(e.width)
            return when (e) {
                is Expr.Const -> e.value and m
                is Expr.Use -> env[e.value] ?: if (scope.inside(e.value)) throw Unmodeled("value before definition ${e.value.name}@0x${e.value.block.toString(16)} phi=${e.value.isPhi} loc=${e.value.loc} w=${e.value.width} def=${e.value.def}") else outsideValue(e.value)
                is Expr.Entry -> if (e.loc == abi.heapBaseLoc) BASE else bind[e] ?: throw Unmodeled("unbound $e")
                is Expr.Unary -> (when (e.op) {
                    UnOp.NEG -> -eval(e.a)
                    UnOp.NOT -> eval(e.a).inv()
                    UnOp.CLZ -> (if (e.width == 8) java.lang.Long.numberOfLeadingZeros(eval(e.a))
                        else Integer.numberOfLeadingZeros(eval(e.a).toInt())).toLong()
                }) and m
                is Expr.Binary -> binary(e) and m
                is Expr.Trunc -> {
                    val ins = when (val a = e.a) {
                        is Expr.Insert -> a
                        is Expr.Use -> a.value.def as? Expr.Insert
                        else -> null
                    }
                    if (ins != null && e.width <= ins.b.width) eval(ins.b) and m else eval(e.a) and m
                }
                is Expr.Ext -> (if (e.signed) sext(eval(e.a), e.a.width) else eval(e.a) and mask(e.a.width)) and m
                is Expr.Insert -> { val bm = mask(e.b.width); (eval(e.a) and bm.inv() or (eval(e.b) and bm)) and m }
                is Expr.Cond -> if (cond(e)) 1 else 0
                is Expr.Select -> if (truth(e.cond)) eval(e.yes) and m else eval(e.no) and m
                is Expr.BoolToInt -> if (truth(e.cond)) 1 else 0
                is Expr.Load -> if (e.width in setOf(1, 2, 4, 8)) mem.read(eval(e.address), e.width) else throw Unmodeled("load width ${e.width}")
                is Expr.CallResult -> if (e.loc == abi.intRetLoc) (callResults[e.call] ?: throw Unmodeled("callres")) and m else throw Unmodeled("callres loc ${e.loc}")
                else -> throw Unmodeled("expr $e")
            }
        }

        private fun binary(e: Expr.Binary): Long {
            val w = e.width
            val a = eval(e.a); val b = eval(e.b)
            val bits = if (w == 8) 63 else 31
            return when (e.op) {
                BinOp.ADD -> a + b; BinOp.SUB -> a - b; BinOp.MUL -> a * b
                BinOp.AND -> a and b; BinOp.OR -> a or b; BinOp.XOR -> a xor b
                BinOp.SHL -> a shl (b.toInt() and bits)
                BinOp.SHR -> (a and mask(w)) ushr (b.toInt() and bits)
                BinOp.SAR -> sext(a, w) shr (b.toInt() and bits)
                else -> throw Unmodeled("op ${e.op}")
            }
        }

        private fun outsideValue(v: SsaValue): Long {
            outside[v]?.let { return it }
            val r = when (val c = scope.canon(v)) {
                is Canon.Const -> c.value
                is Canon.Leaf -> bind[c.key] ?: throw Unmodeled("unbound leaf")
                is Canon.Def -> eval(c.value.def!!)
                Canon.Cycle -> throw Unmodeled("cycle")
            }
            outside[v] = r
            return r
        }
    }

    // ---------------------------------------------------------------- 改写

    private fun resolveUniformRegionPhi(v: SsaValue, region: Set<Long>, seen: MutableSet<SsaValue> = HashSet()): Expr? {
        if (!seen.add(v)) return null
        if (v.block !in region) {
            var cur: Expr = Expr.Use(v)
            val s = HashSet<SsaValue>()
            while (cur is Expr.Use && !cur.value.isPhi && s.add(cur.value)) {
                val d = cur.value.def
                if (d is Expr.Use || d is Expr.Entry || d is Expr.Const) cur = d else break
            }
            return cur
        }
        if (!v.isPhi) {
            val d = v.def ?: return null
            return when (d) {
                is Expr.Use -> resolveUniformRegionPhi(d.value, region, seen)
                is Expr.Entry, is Expr.Const -> d
                else -> null
            }
        }
        val outs = LinkedHashSet<Expr>()
        for (inp in v.phiInputs?.values.orEmpty()) {
            when (inp) {
                is Expr.Use -> {
                    if (inp.value in seen) continue
                    val r = resolveUniformRegionPhi(inp.value, region, HashSet(seen)) ?: return null
                    outs.add(r)
                }
                is Expr.Entry, is Expr.Const -> outs.add(inp)
                else -> return null
            }
        }
        return outs.singleOrNull()
    }

    private fun postCollapseReachable(g: SsaFunction, r: Region): Set<Long> {
        val seen = HashSet<Long>()
        val q = ArrayDeque<Long>()
        if (g.entry !in r.blocks && seen.add(g.entry)) q.add(g.entry)
        while (q.isNotEmpty()) {
            val u = q.removeFirst()
            val nexts = if (u == r.head) listOf(r.yes, r.no).distinct() else g.blocks[u]?.succ.orEmpty()
            for (s in nexts) if (s !in r.blocks && s in g.blocks && seen.add(s)) q.add(s)
        }
        return seen
    }

    private fun canApply(g: SsaFunction, r: Region): Boolean {
        val liveBlocks = postCollapseReachable(g, r)
        val used = HashSet<SsaValue>()
        fun mark(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value.block in r.blocks) used.add(n.value); null } }
        for (b in liveBlocks) {
            val blk = g.blocks.getValue(b)
            if (r.returnReplacement != null && b == r.returnReplacement.first) {
                mark(r.returnReplacement.second)
                continue
            }
            for (p in blk.phis) if (p.live) p.phiInputs!!.forEach { (from, e) -> if (from in liveBlocks && from != r.head) mark(e) }
            for (st in blk.stmts) when (st) {
                is Stmt.Assign -> if (st.value.live) mark(st.value.def)
                is Stmt.Store -> { mark(st.target); mark(st.value) }
                is Stmt.Branch -> if (b != r.head) mark(st.cond)
                is Stmt.Return -> { mark(st.env[abi.intRetLoc]); mark(st.env[abi.fpRetLoc]) }
                is Stmt.Intrinsic -> st.args.forEach(::mark)
                is Stmt.Call -> mark(st.site.indirect)
                else -> {}
            }
        }
        val visited = HashSet<SsaValue>()
        var ok = true
        var failVal: SsaValue? = null
        fun need(v: SsaValue) {
            if (!ok || !visited.add(v)) return
            if (v.isPhi) {
                if (resolveUniformRegionPhi(v, r.blocks) != null) return
                ok = false; failVal = v; return
            }
            if (v.def == null) { ok = false; failVal = v; return }
            SsaBuilder.rewrite(v.def!!) { n -> if (n is Expr.Use && n.value.block in r.blocks) need(n.value); null }
        }
        for (v in used) if (v.loc != Loc.Flags) need(v)
        if (!ok && debug) Logger.INFO("pure-region 0x${r.head.toString(16)} canApply fail v=${failVal?.name}@0x${failVal?.block?.toString(16)} loc=${failVal?.loc} phi=${failVal?.isPhi} inputs=${failVal?.phiInputs}")
        return ok
    }

    private fun apply(g: SsaFunction, r: Region): SsaFunction {
        val blocks = LinkedHashMap<Long, SsaBlock>()
        val head = g.blocks.getValue(r.head)
        val branch = head.stmts.lastOrNull() as? Stmt.Branch
        val branchAddr = branch?.address ?: head.stmts.lastOrNull()?.address ?: head.start
        val liveBlocks = postCollapseReachable(g, r)
        // 区域里定义、区域外还在用的值：定义只依赖区域外的值时挪到入口，uniform region phi 重写为区域外原值，否则放弃整个区域
        val used = HashSet<SsaValue>()
        fun mark(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value.block in r.blocks) used.add(n.value); null } }
        for (b in liveBlocks) {
            val blk = g.blocks.getValue(b)
            if (r.returnReplacement != null && b == r.returnReplacement.first) {
                mark(r.returnReplacement.second)
                continue
            }
            for (p in blk.phis) if (p.live) p.phiInputs!!.forEach { (from, e) -> if (from in liveBlocks && from != r.head) mark(e) }
            for (st in blk.stmts) when (st) {
                is Stmt.Assign -> if (st.value.live) mark(st.value.def)
                is Stmt.Store -> { mark(st.target); mark(st.value) }
                is Stmt.Branch -> if (b != r.head) mark(st.cond)
                is Stmt.Return -> { mark(st.env[abi.intRetLoc]); mark(st.env[abi.fpRetLoc]) }
                is Stmt.Intrinsic -> st.args.forEach(::mark)
                is Stmt.Call -> mark(st.site.indirect)
                else -> {}
            }
        }
        val hoist = LinkedHashSet<SsaValue>()
        val uniformPhiReplacement = HashMap<SsaValue, Expr>()
        var ok = true
        fun need(v: SsaValue) {
            if (v in hoist || v in uniformPhiReplacement) return
            if (v.isPhi) {
                val rep = resolveUniformRegionPhi(v, r.blocks)
                if (rep != null) { uniformPhiReplacement[v] = rep; return }
                ok = false; return
            }
            if (v.def == null) { ok = false; return }
            SsaBuilder.rewrite(v.def!!) { n -> if (n is Expr.Use && n.value.block in r.blocks) need(n.value); null }
            hoist.add(v)
        }
        for (v in used) if (v.loc != Loc.Flags) need(v)
        if (!ok) { if (debug) Logger.INFO("pure-region 0x${r.head.toString(16)} dropped: live-out region phi"); return g }
        fun replaceUniform(e: Expr): Expr = if (uniformPhiReplacement.isEmpty()) e else SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Use) uniformPhiReplacement[n.value] else null
        }
        val order = r.blocks.flatMap { b -> g.blocks.getValue(b).stmts.filterIsInstance<Stmt.Assign>().map { it.value } }
        val hoisted = order.filter { it in hoist }.map { v ->
            if (uniformPhiReplacement.isNotEmpty() && v.def != null) v.def = replaceUniform(v.def!!)
            Stmt.Assign(v)
        }

        for ((b, old) in g.blocks) {
            if (b in r.blocks) continue
            val nb = SsaBlock(old.start, old.instructions)
            nb.idom = old.idom?.let { if (it in r.blocks) r.head else it }
            if (r.returnReplacement != null && b == r.returnReplacement.first) {
                val retAddr = (old.stmts.lastOrNull() as? Stmt.Return)?.address ?: old.start
                nb.stmts.add(Stmt.Return(retAddr, mapOf(abi.intRetLoc to replaceUniform(r.returnReplacement.second))))
            } else {
                nb.phis.addAll(old.phis)
                if (b == r.head) {
                    nb.stmts.addAll(if (branch != null) old.stmts.dropLast(1) else old.stmts); nb.stmts.addAll(hoisted)
                    if (r.yes == r.no) nb.succ.add(r.yes)   // 值区域：结果进了出口 phi，入口直接走到出口
                    else { nb.stmts.add(Stmt.Branch(branchAddr, r.predicate, r.yes, r.no)); nb.succ.addAll(listOf(r.yes, r.no)) }
                } else {
                    nb.stmts.addAll(old.stmts); nb.succ.addAll(old.succ)
                }
            }
            blocks[b] = nb
        }
        if (uniformPhiReplacement.isNotEmpty()) {
            for (b in blocks.values) {
                for (p in b.phis) p.phiInputs?.replaceAll { _, e -> replaceUniform(e) }
                for (i in b.stmts.indices) {
                    val st = b.stmts[i]
                    when (st) {
                        is Stmt.Assign -> st.value.def = st.value.def?.let(::replaceUniform)
                        is Stmt.Store -> b.stmts[i] = st.copy(target = replaceUniform(st.target), value = replaceUniform(st.value))
                        is Stmt.Branch -> b.stmts[i] = st.copy(cond = replaceUniform(st.cond))
                        is Stmt.Return -> b.stmts[i] = st.copy(env = st.env.mapValues { (_, e) -> replaceUniform(e) })
                        is Stmt.Intrinsic -> b.stmts[i] = st.copy(args = st.args.map(::replaceUniform))
                        is Stmt.Call -> {
                            st.site.indirect?.let { st.site.indirect = replaceUniform(it) }
                            st.site.env = st.site.env.mapValues { (_, e) -> replaceUniform(e) }
                        }
                        else -> {}
                    }
                }
            }
        }
        for (b in blocks.values) for (s in b.succ) blocks[s]?.pred?.add(b.start)
        for (t in listOf(r.yes, r.no).distinct()) for (p in blocks.getValue(t).phis) {
            val input = r.phiInputs[p] ?: continue
            p.phiInputs!!.keys.removeAll { it in r.blocks || it == r.head }
            p.phiInputs!![r.head] = replaceUniform(input)
        }
        // 调用/返回现场里残留的区域内值：uniform phi 先替换回区域外原值，其余不是实参/返回值就无所谓，是则由后续解析报错
        fun cleanEnv(env: Map<Loc, Expr>): Map<Loc, Expr> = env.mapValues { (_, e) ->
            val e1 = SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Use && n.value.block in r.blocks && n.value !in hoist) {
                    resolveUniformRegionPhi(n.value, r.blocks)
                } else null
            }
            var inside = false
            SsaBuilder.rewrite(e1) { n -> if (n is Expr.Use && n.value.block in r.blocks && n.value !in hoist) inside = true; null }
            if (inside) Expr.Unknown("region value", e1.width) else e1
        }
        for (b in blocks.values) for (i in b.stmts.indices) {
            val st = b.stmts[i]
            if (st is Stmt.Call) st.site.env = cleanEnv(st.site.env)
            else if (st is Stmt.Return) b.stmts[i] = st.copy(env = cleanEnv(st.env))
        }
        return SsaFunction(g.entry, blocks, g.values, g.unsupported, g.abi)
    }

    companion object {
        /** 解释执行时堆基址(r14)的取值；模拟对象放在堆基址之上 MOCK 处，与镜像堆不重叠 */
        const val BASE = 0x100000000000L
        const val MOCK = 0x300000000L

        fun mask(w: Int): Long = when (w) { 1 -> 0xff; 2 -> 0xffff; 4 -> 0xffffffffL; else -> -1L }
        fun sext(v: Long, w: Int): Long = SsaBuilder.truncate(v, w)
        fun le(data: ByteArray, at: Int, w: Int): Long { var v = 0L; for (i in 0 until w) v = v or ((data[at + i].toLong() and 0xff) shl (8 * i)); return v }
    }
}
