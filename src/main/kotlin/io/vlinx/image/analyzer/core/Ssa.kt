package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** SSA 中的语句 */
sealed interface Stmt {
    val address: Long
    data class Assign(val value: SsaValue) : Stmt { override val address get() = value.address }
    data class Store(override val address: Long, val target: Expr, val value: Expr, val width: Int) : Stmt
    data class Call(override val address: Long, val site: CallSite) : Stmt
    data class Branch(override val address: Long, val cond: Expr, val taken: Long, val fallthrough: Long) : Stmt
    data class Return(override val address: Long, val env: Map<Loc, Expr>) : Stmt
    data class Terminate(override val address: Long) : Stmt
    data class Intrinsic(override val address: Long, val name: String, val args: List<Expr>) : Stmt
}

class SsaBlock(val start: Long, val instructions: List<Long>) {
    val stmts = ArrayList<Stmt>()
    val phis = ArrayList<SsaValue>()
    val succ = LinkedHashSet<Long>()
    val pred = LinkedHashSet<Long>()
    var idom: Long? = null
    /** Unconditional jump target outside this function (e.g. AArch64 safepoint/throw trampoline `b <stub>`). */
    var externalJumpTarget: Long? = null
    override fun toString() = "block 0x${start.toString(16)}"
}

class SsaFunction(
    val entry: Long,
    val blocks: Map<Long, SsaBlock>,
    val values: List<SsaValue>,
    val unsupported: List<String>,
    val abi: TargetAbi = TargetAbi.current()
) {
    /**
     * Returns the first block containing actual Java method instructions, skipping leading
     * stack-overflow prologue checks whose overflow target is a dead/out-of-method trampoline
     * (common on AArch64 where `b.ls` branches to an in-method `b <stub>` trampoline).
     */
    fun effectiveEntryBlock(): SsaBlock? {
        var cur = blocks[entry] ?: return null
        val threadLoc = abi.threadLoc
        val seen = HashSet<Long>()
        fun readsThread(e: Expr, depth: Int = 0): Boolean {
            if (depth > 16) return false
            return when (e) {
                is Expr.Entry -> e.loc == threadLoc
                is Expr.Use -> !e.value.isPhi && e.value.def?.let { readsThread(it, depth + 1) } == true
                is Expr.Load -> readsThread(e.address, depth + 1)
                is Expr.Binary -> readsThread(e.a, depth + 1) || readsThread(e.b, depth + 1)
                is Expr.Unary -> readsThread(e.a, depth + 1)
                is Expr.Ext -> readsThread(e.a, depth + 1)
                is Expr.Trunc -> readsThread(e.a, depth + 1)
                is Expr.Flags -> readsThread(e.a, depth + 1) || readsThread(e.b, depth + 1)
                is Expr.Cond -> readsThread(e.flags, depth + 1)
                else -> false
            }
        }
        fun isDeadTrampoline(target: Long): Boolean {
            val tb = blocks[target] ?: return true
            if (tb.succ.isNotEmpty()) return false
            if (tb.stmts.any { it is Stmt.Store || it is Stmt.Branch }) return false
            val callCount = tb.stmts.count { it is Stmt.Call }
            return callCount == 0 || (callCount == 1 && tb.instructions.size <= 2)
        }
        while (seen.add(cur.start)) {
            if (cur.stmts.any { it is Stmt.Call || it is Stmt.Store || it is Stmt.Return }) break
            val br = cur.stmts.lastOrNull() as? Stmt.Branch ?: break
            if (!readsThread(br.cond)) break
            val takenDead = isDeadTrampoline(br.taken)
            val fallDead = isDeadTrampoline(br.fallthrough)
            if (takenDead == fallDead) break
            val nextId = if (takenDead) br.fallthrough else br.taken
            cur = blocks[nextId] ?: break
        }
        return cur
    }

    fun dump(): String = buildString {
        for (b in blocks.values.sortedBy { it.start }) {
            append("block 0x${b.start.toString(16)} pred=${b.pred.map { it.toString(16) }} succ=${b.succ.map { it.toString(16) }} idom=${b.idom?.toString(16)}\n")
            for (p in b.phis) append("  $p\n")
            for (s in b.stmts) append("  0x${s.address.toString(16)} ").append(when (s) {
                is Stmt.Assign -> s.value.toString()
                is Stmt.Store -> "store${s.width} [${s.target}] = ${s.value}"
                is Stmt.Call -> s.site.toString()
                is Stmt.Branch -> "if ${s.cond} goto 0x${s.taken.toString(16)} else 0x${s.fallthrough.toString(16)}"
                is Stmt.Return -> "return"
                is Stmt.Terminate -> "terminate"
                is Stmt.Intrinsic -> "${s.name}(${s.args.joinToString()})"
            }).append('\n')
        }
        if (unsupported.isNotEmpty()) append("unsupported: $unsupported\n")
    }
}

/**
 * 从机器层控制流图构建 SSA。
 *
 * 值的来源只看到达定义：汇合处放 phi，读取引用支配它的最近一次写入，
 * 与基本块的遍历顺序无关。
 */
internal class SsaBuilder(
    private val flow: NativeValueFlow,
    private val abi: TargetAbi = flow.abi,
    private val callName: (Long) -> String? = { null }
) {
    constructor(flow: NativeValueFlow, callName: (Long) -> String?) : this(flow, flow.abi, callName)

    private val semantics: IsaSemantics = abi.semantics()
    private val insns = flow.instructions.mapValues { (_, i) -> X86Semantics.Insn(i.address, i.size, i.mnemonic, i.operands) }
    private val values = ArrayList<SsaValue>()
    private val unsupported = ArrayList<String>()

    fun build(): SsaFunction {
        val entry = flow.instructions.keys.min()
        val reachable = HashSet<Long>()
        val todo = ArrayDeque(listOf(entry))
        while (todo.isNotEmpty()) { val a = todo.removeLast(); if (reachable.add(a)) todo.addAll(flow.successors[a].orEmpty()) }

        // 基本块：入口、多前驱、前驱有多个后继的指令开始新块
        // 异常处理块总是新块，带异常边的调用总是结束一个块(抛出的调用只有异常边这一个后继，也要切开)
        val handlerStarts = flow.exceptionTargets.values.flatten().toSet()
        val leaders = reachable.filter { a ->
            a == entry || a in handlerStarts || flow.predecessors[a].orEmpty().size != 1 ||
                flow.successors[flow.predecessors[a]!!.first()].orEmpty().size != 1 ||
                flow.predecessors[a]!!.first() !in reachable
        }.toSet()
        val blocks = LinkedHashMap<Long, SsaBlock>()
        for (leader in leaders.sorted()) {
            val list = ArrayList<Long>(); var at = leader
            while (true) {
                list.add(at)
                val next = flow.successors[at].orEmpty()
                if (next.size != 1 || flow.exceptionTargets[at].orEmpty().isNotEmpty()) break
                val n = next.first()
                if (n in leaders) break
                at = n
            }
            blocks[leader] = SsaBlock(leader, list)
        }
        for (b in blocks.values) {
            val last = b.instructions.last()
            for (s in flow.successors[last].orEmpty()) if (s in blocks) { b.succ.add(s); blocks.getValue(s).pred.add(b.start) }
        }
        val effects = HashMap<Long, List<Effect>>()
        for (b in blocks.values) for (a in b.instructions) {
            val preserved = flow.preservedCalls[a].orEmpty()
            val e = semantics.effects(insns.getValue(a), terminating = a in flow.terminatingCalls).map { effect ->
                if (effect is Effect.Call && preserved.isNotEmpty())
                    effect.copy(clobbers = effect.clobbers.filterNot { it is Loc.Reg && it.name in preserved }.toSet())
                else effect
            }
            effects[a] = e
            e.filterIsInstance<Effect.Unsupported>().forEach { unsupported.add("0x${a.toString(16)} ${it.reason}") }
        }

        // 支配树(Cooper-Harvey-Kennedy)
        val rpo = reversePostorder(entry, blocks)
        val index = rpo.withIndex().associate { it.value to it.index }
        val idom = HashMap<Long, Long>(); idom[entry] = entry
        var changed = true
        while (changed) {
            changed = false
            for (b in rpo) {
                if (b == entry) continue
                val preds = blocks.getValue(b).pred.filter { it in idom }
                if (preds.isEmpty()) continue
                var newIdom = preds.first()
                for (p in preds.drop(1)) newIdom = intersect(p, newIdom, idom, index)
                if (idom[b] != newIdom) { idom[b] = newIdom; changed = true }
            }
        }
        for ((b, d) in idom) if (b != entry) blocks.getValue(b).idom = d
        val children = HashMap<Long, MutableList<Long>>()
        for ((b, d) in idom) if (b != entry) children.getOrPut(d) { ArrayList() }.add(b)

        // 支配边界
        val frontier = HashMap<Long, MutableSet<Long>>()
        for (b in rpo) {
            val preds = blocks.getValue(b).pred.filter { it in idom }
            if (preds.size < 2) continue
            for (p in preds) {
                var runner = p
                while (runner != idom[b]) {
                    frontier.getOrPut(runner) { HashSet() }.add(b)
                    runner = idom[runner] ?: break
                    if (runner == entry && idom[b] != entry) { frontier.getOrPut(runner) { HashSet() }.add(b); break }
                }
            }
        }

        // phi 放置：每个被写入的位置，在其定义块的迭代支配边界上
        val defBlocks = HashMap<Loc, MutableSet<Long>>()
        for (b in blocks.values) for (a in b.instructions) for (e in effects.getValue(a)) when (e) {
            is Effect.Write -> defBlocks.getOrPut(e.loc) { HashSet() }.add(b.start)
            is Effect.Call -> e.clobbers.forEach { defBlocks.getOrPut(it) { HashSet() }.add(b.start) }
            is Effect.Intrinsic -> e.writes.forEach { defBlocks.getOrPut(it) { HashSet() }.add(b.start) }
            else -> {}
        }
        val slotWidth = HashMap<Long, Int>()
        for (b in blocks.values) for (a in b.instructions) for (e in effects.getValue(a))
            if (e is Effect.Write && e.loc is Loc.Slot) slotWidth.merge((e.loc as Loc.Slot).offset, widthOf(e)) { x, y ->
                if (x != y) unsupported.add("slot ${(e.loc as Loc.Slot).offset} written with widths $x and $y"); x }
        val phiLocs = HashMap<Long, MutableList<Loc>>()
        for ((loc, defs) in defBlocks) {
            val work = ArrayDeque(defs); val placed = HashSet<Long>()
            while (work.isNotEmpty()) {
                val d = work.removeLast()
                for (f in frontier[d].orEmpty()) if (placed.add(f)) {
                    phiLocs.getOrPut(f) { ArrayList() }.add(loc)
                    if (f !in defs) work.add(f)
                }
            }
        }
        // 异常处理块：caughtReg(x64=rax, arm64=x0) 是抛出的异常对象，每个处理块都放一个 phi(入边取各调用点的异常)
        val exceptionEdges = HashMap<Long, MutableSet<Long>>()   // 处理块 → 带异常边的前驱块
        for (b in blocks.values) {
            val last = b.instructions.last()
            for (t in flow.exceptionTargets[last].orEmpty()) if (t in blocks) exceptionEdges.getOrPut(t) { HashSet() }.add(b.start)
        }
        for (h in exceptionEdges.keys) if (abi.caughtLoc !in phiLocs[h].orEmpty()) phiLocs.getOrPut(h) { ArrayList() }.add(abi.caughtLoc)
        for ((b, locs) in phiLocs) for (loc in locs) {
            val v = newValue(loc, locWidth(loc, slotWidth), b, b)
            v.phiInputs = LinkedHashMap()
            blocks.getValue(b).phis.add(v)
        }

        // 重命名
        val stacks = HashMap<Loc, ArrayDeque<Expr>>()
        fun current(loc: Loc, width: Int): Expr = stacks[loc]?.lastOrNull() ?: Expr.Entry(loc, locWidth(loc, slotWidth))
        fun resolve(e: Expr): Expr = rewrite(e) { x ->
            if (x is Expr.Read) {
                val cur = current(x.loc, x.width)
                // A narrow load from the same little-endian stack address reads
                // the low bytes of the reaching store. Keep the truncation so
                // movsx/movzx can apply their own extension afterwards.
                if (x.loc is Loc.Slot && x.width < cur.width)
                    return@rewrite Expr.Trunc(cur, x.width)
                if (x.loc is Loc.Slot && cur.width != x.width && cur !is Expr.Entry) {
                    unsupported.add("slot ${(x.loc as Loc.Slot).offset} read as ${x.width} but holds ${cur.width}")
                }
                if (abi.isAarch64 && x.loc is Loc.Reg) {
                    (cur as? Expr.Use)?.value?.def?.takeIf { it is Expr.Const && it.width == cur.width } ?: cur
                } else cur
            } else null
        }
        fun walk(bStart: Long) {
            val b = blocks.getValue(bStart)
            val pushed = ArrayList<Loc>()
            fun push(loc: Loc, e: Expr) { stacks.getOrPut(loc) { ArrayDeque() }.addLast(e); pushed.add(loc) }
            for (p in b.phis) push(p.loc, Expr.Use(p))
            // 一条指令的所有读取都取执行前的状态：写入在整条指令处理完后才生效
            val deferred = ArrayList<Pair<Loc, Expr>>()
            for (a in b.instructions) { for (e in effects.getValue(a)) when (e) {
                is Effect.Write -> {
                    val v = newValue(e.loc, widthOf(e), b.start, a)
                    v.def = simplify(resolve(e.value))
                    b.stmts.add(Stmt.Assign(v)); deferred.add(e.loc to Expr.Use(v))
                }
                is Effect.Store -> b.stmts.add(Stmt.Store(a, simplify(resolve(e.address)), simplify(resolve(e.value)), e.width))
                is Effect.Call -> {
                    val env = HashMap<Loc, Expr>()
                    for ((loc, st) in stacks) if (abi.isArgumentLocation(loc)) st.lastOrNull()?.let { env[loc] = it }
                    for (loc in abi.argLocs) if (loc !in env) env[loc] = current(loc, locWidth(loc, slotWidth))
                    e.site.env = env
                    // 间接调用的目标地址也是一次读取：取调用前的值
                    e.site.indirect = e.site.indirect?.let { simplify(resolve(it)) }
                    e.site.handlers = flow.exceptionTargets[a].orEmpty().filter { it in blocks }.toSet()
                    b.stmts.add(Stmt.Call(a, e.site))
                    val preserved = flow.preservedCalls[a].orEmpty()
                    for (loc in e.clobbers) {
                        if (loc is Loc.Reg && loc.name in preserved) continue
                        val w = locWidth(loc, slotWidth)
                        val v = newValue(loc, w, b.start, a)
                        v.def = if (loc == abi.intRetLoc || loc == abi.fpRetLoc) Expr.CallResult(e.site, loc, w) else Expr.Unknown("clobbered by call", w)
                        b.stmts.add(Stmt.Assign(v)); push(loc, Expr.Use(v))
                    }
                }
                is Effect.Branch -> {
                    val fall = flow.successors[a].orEmpty().firstOrNull { it != e.target } ?: e.target
                    b.stmts.add(Stmt.Branch(a, simplify(resolve(e.cond)), e.target, fall))
                }
                is Effect.Jump -> {
                    if (e.target !in blocks) b.externalJumpTarget = e.target
                }
                is Effect.Return -> {
                    val env = HashMap<Loc, Expr>()
                    for (loc in listOf(abi.intRetLoc, abi.fpRetLoc)) env[loc] = current(loc, locWidth(loc, slotWidth))
                    b.stmts.add(Stmt.Return(a, env))
                }
                is Effect.Terminate -> b.stmts.add(Stmt.Terminate(a))
                is Effect.Intrinsic -> {
                    b.stmts.add(Stmt.Intrinsic(a, e.name, e.args.map { simplify(resolve(it)) }))
                    for (loc in e.writes) {
                        val v = newValue(loc, locWidth(loc, slotWidth), b.start, a)
                        v.def = Expr.Unknown("after ${e.name}", v.width)
                        b.stmts.add(Stmt.Assign(v)); push(loc, Expr.Use(v))
                    }
                }
                is Effect.Unsupported -> {}
                is Effect.RequireZero -> {
                    fun zero(e: Expr, seen: MutableSet<SsaValue>): Boolean = when (e) {
                        is Expr.Const -> e.value == 0L
                        is Expr.Use -> seen.add(e.value) && e.value.def?.let { zero(it, seen) } == true
                        is Expr.Ext -> zero(e.a, seen)
                        is Expr.Trunc -> zero(e.a, seen)
                        else -> false
                    }
                    if (!zero(simplify(resolve(e.value)), HashSet())) unsupported.add("0x${a.toString(16)} ${e.reason}")
                }
            }
                for ((loc, v) in deferred) push(loc, v)
                deferred.clear()
            }
            val lastCall = (b.stmts.lastOrNull { it is Stmt.Call } as? Stmt.Call)?.takeIf { it.address == b.instructions.last() }
            for (s in b.succ) for (p in blocks.getValue(s).phis) p.phiInputs!![b.start] =
                // 异常边：caughtLoc 是异常对象；其余寄存器被调用破坏(已由调用的写入表示)
                if (lastCall != null && s in lastCall.site.handlers && p.loc == abi.caughtLoc) Expr.Caught(lastCall.site) else current(p.loc, p.width)
            for (c in children[bStart].orEmpty().sorted()) walk(c)
            for (loc in pushed.asReversed()) stacks.getValue(loc).removeLast()
        }
        walk(entry)
        val kept = blocks.filterKeys { it in idom }
        return SsaFunction(entry, kept, values, unsupported, abi)
    }

    /**
     * 剪枝：从有副作用或决定控制流的语句出发，标出真正被用到的值；其余赋值与 phi 删除。
     * 只含单一输入(或只引用自身)的 phi 用那个输入替换。
     */
    /** 返回折叠掉的平凡 phi → 替代表达式，供已经取出的表达式(如调用实参)同步替换 */
    fun prune(f: SsaFunction, callRoots: (CallSite) -> List<Expr>): (Expr) -> Expr {
        val blocks = f.blocks
        val values = f.values
        // 平凡 phi 折叠
        var changed = true
        val replace = HashMap<SsaValue, Expr>()
        fun resolved(e: Expr): Expr { var x = e; while (x is Expr.Use && x.value in replace) x = replace.getValue(x.value); return x }
        while (changed) {
            changed = false
            for (b in blocks.values) for (p in b.phis) {
                if (p in replace) continue
                val inputs = p.phiInputs!!.values.map(::resolved).filter { !(it is Expr.Use && it.value === p) }.distinct()
                // 异常对象不折叠：处理块里的多处使用必须是同一个对象(折叠后每处都会重新求值)
                if (inputs.size == 1 && inputs.single() !is Expr.Caught) { replace[p] = inputs.single(); changed = true }
            }
        }
        fun sub(e: Expr) = if (replace.isEmpty()) e else rewrite(e) { x -> if (x is Expr.Use && x.value in replace) resolved(x) else null }
        if (replace.isNotEmpty()) {
            for (v in values) { v.def = v.def?.let(::sub); v.phiInputs?.replaceAll { _, e -> sub(e) } }
            for (b in blocks.values) {
                b.phis.removeAll { it in replace }
                b.stmts.replaceAll { st -> when (st) {
                    is Stmt.Store -> st.copy(target = sub(st.target), value = sub(st.value))
                    is Stmt.Branch -> st.copy(cond = sub(st.cond))
                    is Stmt.Return -> st.copy(env = st.env.mapValues { sub(it.value) })
                    is Stmt.Intrinsic -> st.copy(args = st.args.map(::sub))
                    is Stmt.Call -> { st.site.env = st.site.env.mapValues { sub(it.value) }; st.site.indirect = st.site.indirect?.let(::sub); st }
                    else -> st
                } }
            }
        }
        // 活跃标记
        val work = ArrayDeque<SsaValue>()
        fun mark(e: Expr?) { if (e == null) return; rewrite(e) { x -> if (x is Expr.Use && !x.value.live) { x.value.live = true; work.add(x.value) }; null } }
        for (b in blocks.values) for (st in b.stmts) when (st) {
            is Stmt.Store -> { mark(st.target); mark(st.value) }
            is Stmt.Branch -> mark(st.cond)
            is Stmt.Return -> st.env.values.forEach(::mark)
            is Stmt.Intrinsic -> st.args.forEach(::mark)
            is Stmt.Call -> { callRoots(st.site).forEach { mark(sub(it)) }; mark(st.site.indirect) }
            else -> {}
        }
        // 调用结果本身总是保留(调用有副作用，结果可能被 L3 需要)
        for (v in values) if (v.def is Expr.CallResult && !v.live) { v.live = true; work.add(v) }
        while (work.isNotEmpty()) {
            val v = work.removeLast()
            mark(v.def); v.phiInputs?.values?.forEach(::mark)
        }
        for (b in blocks.values) {
            b.phis.removeAll { !it.live }
            b.stmts.removeAll { it is Stmt.Assign && !it.value.live }
        }
        return ::sub
    }

    private fun newValue(loc: Loc, width: Int, block: Long, address: Long): SsaValue =
        SsaValue(values.size, loc, width, block, address).also { values.add(it) }

    private fun widthOf(e: Effect.Write): Int = when (e.loc) {
        is Loc.Reg -> abi.regWidth(e.loc.name)
        is Loc.Slot -> e.value.width
        Loc.Flags -> 0
    }

    private fun locWidth(loc: Loc, slots: Map<Long, Int>): Int = when (loc) {
        is Loc.Reg -> abi.regWidth(loc.name)
        is Loc.Slot -> slots[loc.offset] ?: 8
        Loc.Flags -> 0
    }

    private fun reversePostorder(entry: Long, blocks: Map<Long, SsaBlock>): List<Long> {
        val out = ArrayList<Long>(); val seen = HashSet<Long>()
        val stack = ArrayDeque<Pair<Long, Iterator<Long>>>()
        seen.add(entry); stack.addLast(entry to blocks.getValue(entry).succ.iterator())
        while (stack.isNotEmpty()) {
            val (n, it) = stack.last()
            if (it.hasNext()) { val m = it.next(); if (seen.add(m)) stack.addLast(m to blocks.getValue(m).succ.iterator()) }
            else { out.add(n); stack.removeLast() }
        }
        return out.asReversed()
    }

    private fun intersect(a0: Long, b0: Long, idom: Map<Long, Long>, index: Map<Long, Int>): Long {
        var a = a0; var b = b0
        while (a != b) {
            while (index.getValue(a) > index.getValue(b)) a = idom.getValue(a)
            while (index.getValue(b) > index.getValue(a)) b = idom.getValue(b)
        }
        return a
    }

    companion object {
        val ARGUMENT_REGISTERS: List<Loc> get() = TargetAbi.current().argLocs
        /** Keep stack values regardless of argument count; the callee's proved
         * signature selects which locations are actually arguments. */
        fun isArgumentLocation(loc: Loc) = TargetAbi.current().isArgumentLocation(loc)

        /** 自底向上改写表达式树；f 返回非 null 时替换该结点 */
        fun rewrite(e: Expr, f: (Expr) -> Expr?): Expr {
            f(e)?.let { return it }
            return when (e) {
                is Expr.Unary -> e.copy(a = rewrite(e.a, f))
                is Expr.Binary -> e.copy(a = rewrite(e.a, f), b = rewrite(e.b, f))
                is Expr.Trunc -> e.copy(a = rewrite(e.a, f))
                is Expr.Ext -> e.copy(a = rewrite(e.a, f))
                is Expr.Insert -> e.copy(a = rewrite(e.a, f), b = rewrite(e.b, f))
                is Expr.Flags -> e.copy(a = rewrite(e.a, f), b = rewrite(e.b, f))
                is Expr.Cond -> e.copy(flags = rewrite(e.flags, f))
                is Expr.Select -> e.copy(cond = rewrite(e.cond, f), yes = rewrite(e.yes, f), no = rewrite(e.no, f))
                is Expr.BoolToInt -> e.copy(cond = rewrite(e.cond, f))
                is Expr.Load -> e.copy(address = rewrite(e.address, f))
                is Expr.Float -> e.copy(args = e.args.map { rewrite(it, f) })
                is Expr.Apply -> e.copy(args = e.args.map { rewrite(it, f) })
                else -> e
            }
        }

        /** 只做不改变语义的局部化简：常量折叠、截断/扩展配对抵消 */
        fun simplify(e: Expr): Expr = rewrite(e) { x ->
            when (x) {
                is Expr.Unary -> if (x.op == UnOp.CLZ) {
                    val a = simplify(x.a)
                    if (a is Expr.Const && x.width in setOf(4, 8)) Expr.Const(
                        (if (x.width == 4) Integer.numberOfLeadingZeros(a.value.toInt())
                        else java.lang.Long.numberOfLeadingZeros(a.value)).toLong(), x.width)
                    else x.copy(a = a)
                } else null
                is Expr.Trunc -> {
                    val a = simplify(x.a)
                    when {
                        a.width == x.width -> a
                        a is Expr.Const -> Expr.Const(truncate(a.value, x.width), x.width)
                        a is Expr.Ext && a.a.width == x.width -> a.a
                        a is Expr.Ext && a.a.width > x.width -> Expr.Trunc(a.a, x.width)
                        a is Expr.Trunc -> Expr.Trunc(a.a, x.width)
                        // 部分写入之后取低位：正好是写入的那部分
                        a is Expr.Insert && a.b.width == x.width -> a.b
                        a is Expr.Insert && a.b.width > x.width -> Expr.Trunc(a.b, x.width)
                        else -> Expr.Trunc(a, x.width)
                    }
                }
                is Expr.Ext -> {
                    val a = simplify(x.a)
                    when {
                        a.width == x.width -> a
                        a is Expr.Const && !(x.width == 16 && !x.signed && a.width in setOf(4, 8)) ->
                            Expr.Const(if (x.signed) a.value else unsigned(a.value, a.width), x.width)
                        else -> Expr.Ext(a, x.signed, x.width)
                    }
                }
                is Expr.Binary -> {
                    val a = simplify(x.a); val b = simplify(x.b)
                    // (y + C) - y = C
                    if (x.op == BinOp.SUB && a is Expr.Binary && a.op == BinOp.ADD && a.a == b && a.b is Expr.Const)
                        return@rewrite Expr.Const(truncate((a.b as Expr.Const).value, x.width), x.width)
                    if (a is Expr.Const && b is Expr.Const) fold(x.op, a.value, b.value, x.width)?.let { Expr.Const(it, x.width) } ?: Expr.Binary(x.op, a, b, x.width)
                    else if (b is Expr.Const && b.value == 0L && x.op in setOf(BinOp.ADD, BinOp.SUB, BinOp.OR, BinOp.XOR, BinOp.SHL, BinOp.SHR, BinOp.SAR)) a
                    else Expr.Binary(x.op, a, b, x.width)
                }
                else -> null
            }
        }

        /** 块末尾的调用(其后只有调用破坏寄存器产生的赋值)：带异常边的调用总是结束一个块 */
        fun trailingCall(b: SsaBlock): Stmt.Call? {
            val i = b.stmts.indexOfLast { it is Stmt.Call }
            if (i < 0) return null
            val rest = b.stmts.subList(i + 1, b.stmts.size)
            return if (rest.all { it is Stmt.Assign && (it.value.def is Expr.CallResult || it.value.def is Expr.Unknown) }) b.stmts[i] as Stmt.Call else null
        }

        fun truncate(v: Long, width: Int): Long = when (width) { 1 -> v.toByte().toLong(); 2 -> v.toShort().toLong(); 4 -> v.toInt().toLong(); else -> v }
        fun unsigned(v: Long, width: Int): Long = when (width) { 1 -> v and 0xff; 2 -> v and 0xffff; 4 -> v and 0xffffffffL; else -> v }

        private fun fold(op: BinOp, a: Long, b: Long, w: Int): Long? {
            val r = when (op) {
                BinOp.ADD -> a + b; BinOp.SUB -> a - b; BinOp.MUL -> a * b
                BinOp.AND -> a and b; BinOp.OR -> a or b; BinOp.XOR -> a xor b
                BinOp.SHL -> a shl (b and if (w == 8) 63 else 31).toInt()
                BinOp.SAR -> truncate(a, w) shr (b and if (w == 8) 63 else 31).toInt()
                BinOp.SHR -> unsigned(a, w) ushr (b and if (w == 8) 63 else 31).toInt()
                else -> return null
            }
            return truncate(r, w)
        }
    }
}
