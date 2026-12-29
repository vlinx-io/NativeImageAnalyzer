package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.logging.Logger

/**
 * 整段内联的 JDK 方法还原成一次调用(方案：plans/impl/内联JDK方法区域还原方案_20260926_1800.md)。
 *
 * 实例：内联栈里紧挨用户帧的 API 帧相同、用户行号相同的一组调用。
 * 区域：这些调用的最近公共支配块到最近公共后支配块之间，入口沿支配树向上吸收只属于 API 的代码。
 * 核验：区域内只有本实例与运行时的调用；只从入口进、从出口出；区域外只用到一个区域内的值(返回值)；
 * 异常出口的异常对象及用户状态保持一致；实参与 API 签名一一对应。任何一条不满足就不动。
 */
internal class ApiRegions(
    private val f: SsaFunction,
    private val binary: BinaryFile,
    private val stackOf: (CallSite) -> List<SVMMethodMapping.ResolvedInlineFrame>?,
    private val runtime: (CallSite) -> Boolean,
    /** 分配桩调用分配的类型；不是分配桩时为 null */
    private val allocatedType: (CallSite) -> String? = { null },
    /** 签名查不到的方法自己读取的参数位置(从它的机器码看)；查不到时为 null */
    private val calleeReads: (Long) -> Set<Loc>? = { null },
) {
    private val abi = f.abi
    private val callSize: Long = abi.defaultCallInsnSize.toLong()
    private val debug = System.getenv("NIA_API_DEBUG") == "1"
    private fun log(s: String) { if (debug) Logger.INFO("api-region $s") }
    private fun argLocs(site: CallSite): List<Loc>? = site.target?.let { t -> Signatures.at(binary, t)?.locations(abi.defaultStackParamBase, abi)?.map { it.first } ?: calleeReads(t)?.toList() }
    private val tails = TailMerge(runtime, ::argLocs, allocatedType, abi = abi)

    class Result(val ssa: SsaFunction, val calls: Map<CallSite, CorePipeline.ResolvedCall>)

    /**
     * 只识别、不替换：列出方法里整段内联的 JDK 方法实例(API@用户行号)。
     * 区域替换(collapse)的实参对应还不可靠(常量实参会被错配)，暂不启用；这些方法整体退回旧流水线，
     * 回退原因里注明是哪些内联调用没有还原。
     */
    fun inlinedApis(): List<String> {
        val out = LinkedHashSet<String>()
        for (b in f.blocks.values) for (st in b.stmts) if (st is Stmt.Call && !runtime(st.site)) {
            val stack = stackOf(st.site) ?: continue
            if (stack.size < 3) continue
            val api = stack[stack.size - 2]
            if (Signatures.shapes(binary, api.className, api.methodName).none { it.isPublic }) continue
            out.add("${api.className}.${api.methodName}@${stack.last().sourceLineNumber}")
        }
        return out.toList()
    }

    private data class Key(val owner: String, val name: String, val userLine: Int)
    private val CONCAT_OWNER = "com.oracle.svm.enterprise.core.sboutlining.c"

    fun collapse(): Result {
        val sites = LinkedHashMap<Key, MutableList<Pair<Long, Stmt.Call>>>()
        for (b in f.blocks.values) for (st in b.stmts) if (st is Stmt.Call && !runtime(st.site)) {
            val stack = stackOf(st.site) ?: continue
            if (stack.size < 3) continue      // 至少：内部调用 ← API ← 用户
            val api = stack[stack.size - 2]
            sites.getOrPut(Key(api.className, api.methodName, stack.last().sourceLineNumber)) { ArrayList() }.add(b.start to st)
        }
        var g = f
        val resolved = HashMap<CallSite, CorePipeline.ResolvedCall>()
        for ((key, calls) in sites) {
            try {
                val r = collapseOne(g, key, calls) ?: continue
                g = r.ssa; r.calls.forEach { resolved[it.site] = it }
            } catch (t: Throwable) { log("${key.owner}.${key.name}@${key.userLine}: ${t.javaClass.simpleName} ${t.message}") }
        }
        return Result(g, resolved)
    }

    /** Only a proved char invocation may own existing lock fields. Generic API
     * collapsing retains its original store rules and remains experimental. */
    private var charStores: Set<Stmt.Store>? = null
    fun collapseCharPrints(): Result {
        val proof = InlinedCharPrint(f, binary, stackOf, allocatedType)
        if (!proof.hasCandidate()) return Result(f, emptyMap())
        val initial = SsaCheckpoint(f)
        var g = f
        val resolved = HashMap<CallSite, CorePipeline.ResolvedCall>()
        // Runtime branch pruning removed the allocation fast paths. Recompute
        // dominance on that actual CFG before using slow-path provenance.
        tails.computeDominators(g.entry, g.blocks)
        // Only merge equivalent continuations after duplicated write(String)
        // calls. These tails include user code: compare every store and do not
        // move a memory read from before one call to after it. The calls remain.
        val exactTails = TailMerge(runtime, ::argLocs, allocatedType, compareAllStores = true, abi = abi)
        for (sites in proof.duplicatedWrites()) {
            val checkpoint = SsaCheckpoint(g)
            try {
                val homes = g.blocks.filterValues { b -> b.stmts.any { it is Stmt.Call && it.site in sites } }.keys
                exactTails.mergeTails(g, sites, homes, emptyList())?.let { g = it }
            } catch (t: Exception) { checkpoint.restore(); log("char continuation rejected: ${t.message}") }
        }
        val plans = InlinedCharPrint(g, binary, stackOf, allocatedType).plans()
        log("char-print proved ${plans.size} candidates")
        for (plan in plans) {
            if (plan.calls.any { (_, st) -> g.blocks.values.none { st in it.stmts } }) continue
            val checkpoint = SsaCheckpoint(g)
            charStores = plan.stores
            try {
                var candidate = g
                plan.terminal?.let { site ->
                    val home = candidate.blocks.values.single { b -> b.stmts.any { it is Stmt.Call && it.site === site } }
                    val index = home.stmts.indexOfFirst { it is Stmt.Call && it.site === site }
                    tails.splitAfter(candidate, home.start, index)?.let { candidate = it.first }
                }
                val present = plan.calls.map { (_, st) ->
                    candidate.blocks.values.single { st in it.stmts }.start to st
                }
                val sig = CoreSignature("java.io.PrintStream", "print", listOf("char"), "void", false, true)
                val result = collapseOne(candidate, Key(sig.owner, sig.name, -1), present, sig, plan.args)
                if (result == null) { checkpoint.restore(); continue }
                g = result.ssa; result.calls.forEach { resolved[it.site] = it }
            } catch (t: Exception) {
                checkpoint.restore(); log("char-print rejected: ${t.javaClass.simpleName} ${t.message}")
            } finally { charStores = null }
        }
        if (resolved.isEmpty()) { initial.restore(); return Result(f, emptyMap()) }
        return Result(g, resolved)
    }

    // ---------------------------------------------------------------- 支配与后支配

    private fun dominators(g: SsaFunction): Map<Long, Long?> = g.blocks.mapValues { it.value.idom }

    private fun dominates(g: SsaFunction, a: Long, b: Long): Boolean {
        var x: Long? = b; var n = 0
        while (x != null && n++ < 100000) { if (x == a) return true; val up = g.blocks[x]?.idom; if (up == x) return false; x = up }
        return false
    }

    private fun commonDominator(g: SsaFunction, blocks: Collection<Long>): Long? {
        fun chain(b: Long): List<Long> { val out = ArrayList<Long>(); var x: Long? = b; while (x != null && x !in out) { out.add(x); x = g.blocks[x]?.idom?.takeIf { it != x } }; return out }
        val chains = blocks.map(::chain)
        return chains.first().firstOrNull { d -> chains.all { d in it } }
    }

    /** 后支配：只通向终止(抛出)的块不参与；返回块连到虚拟出口 */
    private fun postDominators(g: SsaFunction, exitsOverride: Set<Long>? = null): Map<Long, Set<Long>> {
        val exits = exitsOverride ?: g.blocks.values.filter { b -> b.stmts.any { it is Stmt.Return } }.map { it.start }.toSet()
        // 能到达出口的块
        val reach = HashSet<Long>(exits); var changed = true
        while (changed) { changed = false; for (b in g.blocks.values) if (b.start !in reach && b.succ.any { it in reach }) { reach.add(b.start); changed = true } }
        val all = reach.toSet()
        val pdom = HashMap<Long, Set<Long>>()
        for (b in all) pdom[b] = if (b in exits) setOf(b) else all
        changed = true
        while (changed) {
            changed = false
            for (b in all) {
                if (b in exits) continue
                val succ = g.blocks.getValue(b).succ.filter { it in all }
                if (succ.isEmpty()) continue
                val meet = succ.map { pdom.getValue(it) }.reduce { x, y -> x intersect y } + b
                if (meet != pdom[b]) { pdom[b] = meet; changed = true }
            }
        }
        return pdom
    }

    // ---------------------------------------------------------------- 一个实例

    /**
     * 整段内联的字符串拼接(拼接辅助方法 c.String(配方) 被内联)：每处拼接按用户帧的字节码位置分组，
     * 区域换成一次拼接调用。各元素由 operands 从区域里的辅助调用取出(须经 JDK 字节码核实)。
     */
    fun collapseConcats(operands: (SsaFunction, List<Stmt.Call>, CoreSignature) -> List<Expr>?): Result {
        // 一处拼接：辅助方法(配方)、所在用户方法、在其中的字节码位置
        data class ConcatKey(val first: String, val second: Int, val user: String)
        val sites = LinkedHashMap<ConcatKey, MutableList<Pair<Long, Stmt.Call>>>()
        // 同一处拼接里的运行时调用(内联的 getBytes 留下的数组复制、分配)：跟着所在的那份实例走
        val runtimeSites = HashMap<ConcatKey, MutableSet<CallSite>>()
        for (b in f.blocks.values) for (st in b.stmts) if (st is Stmt.Call) {
            val stack = stackOf(st.site) ?: continue
            val i = stack.indexOfFirst { it.className == CONCAT_OWNER && it.methodName.startsWith("String(") }
            if (i < 0 || i != stack.size - 2) continue
            val user = stack.last()
            if (user.bci < 0) continue
            val key = ConcatKey(stack[i].methodName, user.bci, user.qualifiedName)
            if (runtime(st.site)) {
                // Allocation slow paths can inherit a preceding concat frame
                // even when their hub argument names the caller's next object.
                // Such a call must not extend the concat region past its result.
                // A concat allocates only its byte storage and resulting String;
                // other allocations remain in the graph for the caller to emit.
                val allocated = allocatedType(st.site)
                if (allocated == null || allocated == "byte[]" || allocated == "java.lang.String")
                    runtimeSites.getOrPut(key) { HashSet() }.add(st.site)
            }
            else sites.getOrPut(key) { ArrayList() }.add(b.start to st)
        }
        var g = f
        if (sites.isNotEmpty() && System.getenv("NIA_API_DUMP") == "1") Logger.INFO("api-dump before concat collapse:\n" + f.dump())
        val resolved = HashMap<CallSite, CorePipeline.ResolvedCall>()
        for ((key, all) in sites) {
            val sig = Signatures.concatRecipe(CONCAT_OWNER, key.first) ?: continue
            val pending = all.map { it.second.site }.toMutableSet()
            val runtimePending = runtimeSites[key].orEmpty().toMutableSet()
            // 循环展开后同一处拼接有好几份副本(字节码位置相同)：按控制流切开，一份一份换
            while (pending.isNotEmpty()) {
                val parts = instances(g, pending + runtimePending)
                log("concat ${key.first}@${key.second}: ${parts.size} instances ${parts.map { p -> p.map { "0x" + it.second.address.toString(16) } }}")
                val whole = parts.firstOrNull { p -> p.any { it.second.site in pending } } ?: break
                val instance = whole.filter { it.second.site in pending }
                val ownRuntime = whole.filter { it.second.site in runtimePending }.map { it.second.site }.toSet()
                log("concat ${key.first}@${key.second}: runtime ${ownRuntime.map { "0x" + it.address.toString(16) }}")
                pending.removeAll(instance.map { it.second.site }.toSet()); runtimePending.removeAll(ownRuntime)
                var found = operands(g, instance.map { it.second } + whole.filter { it.second.site in ownRuntime }.map { it.second }, sig)
                // 认不出操作数：可能是 API 内部分支的另一边带着认不出的值(如被调用破坏的寄存器)，固定走一边再认
                var prunedForOperands = false
                if (found == null) tails.pruneInternalBranches(g, instance.map { it.second.site }.toSet(), instance.map { it.first }.toSet())?.let { g2 ->
                    g = g2; prunedForOperands = true
                    val stmts = g.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
                    found = operands(g, stmts.filter { st -> instance.any { it.second.site === st.site } || st.site in ownRuntime }, sig)
                }
                if (found == null) {
                    log("concat ${key.first}@${key.second}: operands not proved")
                    if (prunedForOperands) instance.first().second.site.let { site -> resolved[site] = CorePipeline.ResolvedCall(CoreSignature("<unresolved>",
                        "rewritten but the concatenation ${key.first}@${key.second} was not collapsed [未还原的内联 JDK 调用: 字符串拼接]", emptyList(), "?", true, true), emptyList(), site, null, "unresolved") }
                    continue
                }
                val args = found!!
                val k = Key(CONCAT_OWNER, key.first, key.second)
                // 这份实例的运行时调用所在的块(切块、合并后按调用重新找)：区域也要包住它们
                fun runtimeHomes(h: SsaFunction): Set<Long> =
                    h.blocks.filter { (_, blk) -> blk.stmts.any { st -> st is Stmt.Call && st.site in ownRuntime } }.keys
                // 实例里仍在图中的调用(剪掉 API 内部分支后，另一边的调用随之消失)，所在块按当前的图重新找
                fun present(h: SsaFunction) = instance.mapNotNull { (_, c) ->
                    h.blocks.entries.firstOrNull { (_, blk) -> blk.stmts.any { it === c } }?.let { it.key to c } }
                fun attempt(h: SsaFunction) = try { collapseOne(h, k, present(h), sig, args, runtimeHomes(h)) } catch (t: Throwable) { log("concat ${key.first}@${key.second}: ${t.javaClass.simpleName} ${t.message}"); null }
                fun sitesOf(h: SsaFunction) = present(h).map { it.second.site }.toSet()
                fun homesOf(h: SsaFunction) = present(h).map { it.first }.toSet()
                // 收不拢时：可能是快路径之后的代码被整段复制、各路径迟迟不汇合，两段尾部等价时合并后再试。
                // 仍收不拢：API 内部的分支两边各自复制了后续代码且优化得不同，固定走一边再试。
                // 合并与剪枝都是就地改写、语义不变的：无论随后收拢与否都用改写后的图
                var r = attempt(g)
                var rewritten = false
                if (r == null) tails.mergeTails(g, sitesOf(g), homesOf(g), args)?.let { g = it; rewritten = true; r = attempt(g) }
                if (r == null) tails.pruneInternalBranches(g, sitesOf(g), homesOf(g))?.let {
                    g = it; rewritten = true
                    r = attempt(g) ?: tails.mergeTails(g, sitesOf(g), homesOf(g), args)?.let { m -> g = m; attempt(g) }
                }
                // 改写的等价性用到"区域里只有拼接自己的副作用"，由收拢时的核验保证；收不拢就整个方法退回。
                // 用占位退回(与认不出的调用相同)：本方法看得到的类型事实照常登记
                if (r == null && (rewritten || prunedForOperands)) {
                    val site = instance.first().second.site
                    resolved[site] = CorePipeline.ResolvedCall(CoreSignature("<unresolved>", "rewritten but the concatenation ${key.first}@${key.second} was not collapsed [未还原的内联 JDK 调用: 字符串拼接]",
                        emptyList(), "?", true, true), emptyList(), site, null, "unresolved")
                }
                val done = r ?: continue
                g = done.ssa; done.calls.forEach { resolved[it.site] = it }
            }
        }
        return Result(g, resolved)
    }

    /**
     * 把同一组调用分成一份一份：块内以组外的调用(别的语句的调用)为界切成段；从每个调用所在的段沿控制流往后走，
     * 碰到组外调用就停。一份拼接里的各条路径(快路径、正常路径)最后在同一处汇合，往后走到的段有交集；
     * 不同副本之间隔着别的语句的调用，往后走不到一起。按"往后走到的段有交集"合并。
     */
    private fun instances(g: SsaFunction, group: Set<CallSite>): List<List<Pair<Long, Stmt.Call>>> {
        data class Seg(val block: Long, val index: Int)
        val segCount = HashMap<Long, Int>()
        val home = LinkedHashMap<CallSite, Pair<Seg, Pair<Long, Stmt.Call>>>()
        for ((b, blk) in g.blocks) {
            var seg = 0
            for (st in blk.stmts) if (st is Stmt.Call) {
                if (st.site in group) home[st.site] = Seg(b, seg) to (b to st)
                else if (!runtime(st.site)) seg++
            }
            segCount[b] = seg
        }
        fun reach(from: Seg): Set<Seg> {
            val seen = HashSet<Seg>(); val todo = ArrayDeque(listOf(from))
            while (todo.isNotEmpty()) {
                val x = todo.removeFirst()
                if (!seen.add(x)) continue
                if (x.index < segCount.getValue(x.block)) continue          // 段后面是组外调用：停
                for (s in g.blocks.getValue(x.block).succ) if (s in g.blocks) todo.add(Seg(s, 0))
            }
            return seen
        }
        // 往前回溯：碰到组外调用就停。快路径(如 s1 为空时直接 new String(s2))之后的代码可能被整段复制，
        // 与正常路径往后走不到一起，但往前都回到同一处判断
        fun back(from: Seg): Set<Seg> {
            val seen = HashSet<Seg>(); val todo = ArrayDeque(listOf(from))
            while (todo.isNotEmpty()) {
                val x = todo.removeFirst()
                if (!seen.add(x)) continue
                if (x.index > 0) continue                                     // 段前面是组外调用：停
                for (p in g.blocks.getValue(x.block).pred) if (p in g.blocks) todo.add(Seg(p, segCount.getValue(p)))
            }
            return seen
        }
        val sites = home.keys.toList()
        val reached = sites.associateWith { reach(home.getValue(it).first) }
        val before = sites.associateWith { back(home.getValue(it).first) }
        // 用到的 API 内部位置(内联帧里 API 之下各帧的方法与字节码位置)
        fun inner(site: CallSite) = stackOf(site)?.let { st -> st.take(maxOf(0, st.size - 2)).map { f -> f.qualifiedName + "@" + f.bci } }.orEmpty()
        // 同一次调用里，同一个内部位置的(非运行时)调用不会一个走到另一个(尾部复制出的在互不相交的路径上)；走得到的是另一份
        // (如循环剥出的第一次迭代，做完接着走进循环里那一份)
        val doms = HashMap<Long, MutableSet<Long>>()
        run {
            val all = g.blocks.keys
            for (b in all) doms[b] = if (b == g.entry) hashSetOf(b) else HashSet(all)
            var changed = true
            while (changed) {
                changed = false
                for ((b, blk) in g.blocks) {
                    if (b == g.entry) continue
                    val preds = blk.pred.filter { it in g.blocks }
                    val meet = if (preds.isEmpty()) HashSet() else preds.map { doms.getValue(it) }.reduce { x, y -> (x intersect y).toMutableSet() }.toMutableSet()
                    meet.add(b)
                    if (meet != doms[b]) { doms[b] = meet; changed = true }
                }
            }
        }
        // 往后走、不沿回边(目标块支配出发块的边，即进入下一轮循环)：同一份里的调用绕一圈循环能走到自己的副本，那不算
        fun forward(from: Seg): Set<Seg> {
            val seen = HashSet<Seg>(); val todo = ArrayDeque(listOf(from))
            while (todo.isNotEmpty()) {
                val x = todo.removeFirst()
                if (!seen.add(x)) continue
                if (x.index < segCount.getValue(x.block)) continue
                for (t in g.blocks.getValue(x.block).succ) if (t in g.blocks && t !in doms.getValue(x.block)) todo.add(Seg(t, 0))
            }
            return seen
        }
        val ahead = sites.associateWith { forward(home.getValue(it).first) }
        // 用到的位置连同拼接辅助方法那一帧(第几个元素)
        fun position(site: CallSite) = stackOf(site)?.let { st -> st.take(maxOf(0, st.size - 1)).map { f -> f.qualifiedName + "@" + f.bci } }.orEmpty()
        fun conflict(a: CallSite, b: CallSite) = !runtime(a) && !runtime(b) && position(a) == position(b) &&
            (home.getValue(b).first in ahead.getValue(a) || home.getValue(a).first in ahead.getValue(b))

        // 通常的分法：往后走到一起的连成一组；往前回溯到一起、用到的内部位置互不重叠的两组(快路径与正常路径)再合并
        fun partition(members: List<CallSite>): List<List<CallSite>> {
            val parent = members.associateWith { it }.toMutableMap()
            fun find(x: CallSite): CallSite { var r = x; while (parent[r] !== r) r = parent[r]!!; return r }
            for (i in members.indices) for (j in i + 1 until members.size)
                if (reached.getValue(members[i]).any { it in reached.getValue(members[j]) }) parent[find(members[i])] = find(members[j])
            var merged = true
            while (merged) {
                merged = false
                val groups = members.groupBy(::find).values.toList()
                loop@ for (x in groups.indices) for (y in x + 1 until groups.size) {
                    val gx = groups[x]; val gy = groups[y]
                    if (gx.none { a -> gy.any { b -> before.getValue(a).any { it in before.getValue(b) } } }) continue
                    val px = gx.flatMap(::inner).toSet(); val py = gy.flatMap(::inner).toSet()
                    if (px.any { it in py }) continue
                    parent[find(gx.first())] = find(gy.first()); merged = true; break@loop
                }
            }
            return members.groupBy(::find).values.toList()
        }

        // 一组里有冲突(两份副本连在了一起)时的分法：先按支配关系连起先后几步(不合并有冲突的两组)；再把往前回溯到一起、
        // 位置互不重叠的两组合并，每次先合并共同支配块最深的一对(同一份的快路径与正常路径在紧挨着的判断处分开，
        // 往前回溯穿过循环连到另一份的，共同支配块浅)
        fun partitionCopies(members: List<CallSite>): List<List<CallSite>> {
            val order = HashMap<CallSite, Int>()
            for ((_, blk) in g.blocks) blk.stmts.forEachIndexed { k, st -> if (st is Stmt.Call) order[st.site] = k }
            fun blockOf(c: CallSite) = home.getValue(c).second.first
            fun dom(a: CallSite, b: CallSite) = if (blockOf(a) == blockOf(b)) order.getValue(a) < order.getValue(b) else blockOf(a) in doms.getValue(blockOf(b))
            val parent = members.associateWith { it }.toMutableMap()
            fun find(x: CallSite): CallSite { var r = x; while (parent[r] !== r) r = parent[r]!!; return r }
            fun groupOf(x: CallSite) = members.filter { find(it) === find(x) }
            for (i in members.indices) for (j in i + 1 until members.size) {
                val a = members[i]; val b = members[j]
                if (find(a) === find(b) || !(dom(a, b) || dom(b, a)) || !reached.getValue(a).any { it in reached.getValue(b) }) continue
                if (groupOf(a).any { x -> groupOf(b).any { y -> conflict(x, y) } }) continue
                parent[find(a)] = find(b)
            }
            fun depth(gx: List<CallSite>, gy: List<CallSite>): Int {
                val common = (gx + gy).map { doms.getValue(blockOf(it)) }.reduce { p, q -> (p intersect q).toMutableSet() }
                return common.maxOfOrNull { doms.getValue(it).size } ?: 0
            }
            var merged = true
            while (merged) {
                merged = false
                val groups = members.groupBy(::find).values.toList()
                var best: Pair<List<CallSite>, List<CallSite>>? = null; var bestDepth = -1
                for (x in groups.indices) for (y in x + 1 until groups.size) {
                    val gx = groups[x]; val gy = groups[y]
                    if (gx.none { a -> gy.any { b -> before.getValue(a).any { it in before.getValue(b) } } }) continue
                    if (gx.flatMap(::inner).toSet().any { it in gy.flatMap(::inner).toSet() }) continue
                    val d = depth(gx, gy)
                    if (d > bestDepth) { bestDepth = d; best = gx to gy }
                }
                best?.let { (gx, gy) -> parent[find(gx.first())] = find(gy.first()); merged = true }
            }
            return members.groupBy(::find).values.toList()
        }

        val result = partition(sites).flatMap { grp -> if (grp.any { a -> grp.any { b -> a !== b && conflict(a, b) } }) partitionCopies(grp) else listOf(grp) }
        return result.map { cs -> cs.map { home.getValue(it).second } }.sortedBy { calls -> calls.minOf { it.second.address } }
    }

    private data class CollapseOutcome(val ssa: SsaFunction, val calls: List<CorePipeline.ResolvedCall>)

    private data class ScalarReplacedEncode(
        val encodeBlock: Long,
        val encodeStmt: Stmt.Call,
        val getBytesSig: CoreSignature,
        val charsetExpr: Expr?,
        val absorbedExitPhis: Set<SsaValue>,
        val copyChainVals: Set<SsaValue>,
    )

    private data class EncodeUse(val block: Long, val stmt: Stmt.Call, val loc: Loc)

    private fun collapseOne(g: SsaFunction, key: Key, calls: List<Pair<Long, Stmt.Call>>,
                            sigOverride: CoreSignature? = null, argsOverride: List<Expr>? = null,
                            /** 同属这次调用的运行时调用(数组复制、分配)所在的块：区域也要包住它们 */ extraHomes: Set<Long> = emptySet()): CollapseOutcome? {
        val tag = "${key.owner}.${key.name}@${key.userLine}"
        val sig = sigOverride ?: apiSignature(key, calls.map { it.second.site }) ?: run { log("$tag: no signature"); return null }
        val operandOrigins = argsOverride?.map(RegionOperandOrigins::resolve)
        keep = HashSet<SsaValue>().also { out ->
            fun visit(e: Expr) { SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && out.add(n.value)) n.value.def?.let(::visit); null } }
            operandOrigins?.forEach(::visit)
        }
        val instance = calls.map { it.second.site }.toSet()
        val homes = calls.map { it.first }.toSet() + extraHomes.filter { it in g.blocks }
        var entry = commonDominator(g, homes) ?: run { log("$tag: no common dominator"); return null }
        var pdom = postDominators(g)
        // 只通向抛出的调用块(如拼接长度溢出时抛 OutOfMemoryError)没有后支配块：不参与定出口，仍在区域里
        var returning = homes.filter { pdom[it] != null }
        // 若整处拼接位于只抛异常的分支里(如 `throw new MyException("msg: " + id)`), 以调用方自身的终止块作为虚拟出口重算后支配，
        // 仍排除拼接内部抛 OutOfMemoryError/InternalError/NegativeArraySizeException 的块。
        if (returning.isEmpty() && key.owner == CONCAT_OWNER) {
            // First: if any terminal block in `homes` also contains the user throw after the last concat call
            // (e.g. `newString(...)` immediately followed by `FactoryThrowMethodHolder.MyException_constructor_...`),
            // split right after the last concat call so the user throw becomes a separate exit block!
            for (bid in homes) {
                val b = g.blocks[bid] ?: continue
                val isTerminal = b.stmts.any { it is Stmt.Terminate } || b.succ.isEmpty()
                if (!isTerminal) continue
                val lastConcatIdx = b.stmts.indexOfLast { st -> st is Stmt.Call && st.site in instance }
                if (lastConcatIdx >= 0) {
                    var cutIdx = lastConcatIdx
                    val lastConcatAddr = b.stmts[lastConcatIdx].address
                    while (cutIdx + 1 < b.stmts.size && b.stmts[cutIdx + 1] is Stmt.Assign && b.stmts[cutIdx + 1].address == lastConcatAddr) {
                        cutIdx++
                    }
                    if (cutIdx < b.stmts.lastIndex) {
                        val afterStmts = b.stmts.subList(cutIdx + 1, b.stmts.size)
                        val afterInternal = afterStmts.filterIsInstance<Stmt.Call>().any { c ->
                            val st = stackOf(c.site).orEmpty()
                            val tn = c.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                            st.any { it.className == CONCAT_OWNER || it.className.endsWith("StringConcatHelper") } ||
                                tn.contains("ImplicitExceptions.") || tn.contains("OutOfMemoryError") ||
                                tn.contains("InternalError") || tn.contains("NegativeArraySizeException") ||
                                tn.contains("IndexOutOfBounds")
                        }
                        if (!afterInternal) {
                            tails.splitAfter(g, bid, cutIdx)?.let { (g2, _) ->
                                return collapseOne(g2, key, calls, sigOverride, argsOverride, extraHomes)
                            }
                        }
                    }
                }
            }
            val reachableFromEntry = HashSet<Long>()
            val q = ArrayDeque<Long>().apply { add(entry) }
            while (q.isNotEmpty()) {
                val u = q.removeFirst()
                if (!reachableFromEntry.add(u)) continue
                g.blocks[u]?.succ?.filter { it in g.blocks }?.forEach(q::add)
            }
            val throwExits = reachableFromEntry.filterTo(HashSet()) { bid ->
                if (bid in homes) return@filterTo false
                val b = g.blocks[bid] ?: return@filterTo false
                val isTerminal = b.stmts.any { it is Stmt.Terminate } || b.succ.isEmpty()
                if (!isTerminal) return@filterTo false
                val blkCalls = b.stmts.filterIsInstance<Stmt.Call>()
                // Exclude concat-internal overflow/error throw blocks (OOM / InternalError / NegativeArraySizeException).
                val isInternalConcatThrow = blkCalls.any { c ->
                    val st = stackOf(c.site).orEmpty()
                    val tn = c.site.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                    st.any { it.className == CONCAT_OWNER || it.className.endsWith("StringConcatHelper") } ||
                        tn.contains("ImplicitExceptions.") || tn.contains("OutOfMemoryError") ||
                        tn.contains("InternalError") || tn.contains("NegativeArraySizeException") ||
                        tn.contains("IndexOutOfBounds")
                }
                !isInternalConcatThrow
            }
            if (throwExits.isNotEmpty()) {
                pdom = postDominators(g, throwExits)
                returning = homes.filter { pdom[it] != null }
            }
        }
        if (returning.isEmpty()) { log("$tag: call block never returns"); return null }
        if (debug) log("$tag: pdom candidates ${returning.map { h -> "0x" + h.toString(16) + ":" + pdom.getValue(h).map { "0x" + it.toString(16) } }}")
        var exit = returning.map { h -> pdom.getValue(h) }
            .reduce { a, b -> a intersect b }.let { common ->
                // 最近的：被其余公共后支配块都后支配的那一个之外……取离调用最近的(后支配集合最大的)
                common.filter { it !in homes }.maxByOrNull { pdom[it]?.size ?: 0 }
            } ?: run { log("$tag: no common postdominator"); return null }
        if (exit in homes) { log("$tag: exit is a call block"); return null }
        // 出口块开头是给区域里新分配的对象写字段(内联构造的收尾)：把这几条切进区域，出口从后半块开始
        run {
            // 沿直线往后：只有赋值的块跳过；遇到以构造写入开头的块，把写入切进区域(连同途经的块)
            var walk = exit; val passed = ArrayList<Long>(); var steps = 0
            while (steps++ < 8) {
                val xb = g.blocks[walk] ?: break
                if (xb.pred.size != 1 && walk != exit) break
                // 块开头连续的赋值与构造写入里，最后一条构造写入(之后可能还有调用、线程内存的写入等用户代码)
                val lead = xb.stmts.takeWhile { it is Stmt.Assign || it is Stmt.Store && ownStore(it, instance) }
                val k = lead.indexOfLast { it is Stmt.Store }
                val head = if (k >= 0) xb.stmts.take(k + 1) else emptyList()
                if (k >= 0 && head.all { it is Stmt.Assign || it is Stmt.Store && ownStore(it, instance) }) {
                    tails.splitAfter(g, walk, k)?.let { (g2, _) -> return collapseOne(g2, key, calls, sigOverride, argsOverride, extraHomes + passed + walk) }
                    break
                }
                if (xb.stmts.any { it !is Stmt.Assign } || xb.succ.size != 1) break
                passed.add(walk); walk = xb.succ.single()
            }
        }
        // 出口块只是在给区域里新分配的对象写字段(内联的构造，如 newString 写 value/coder)：它也属于区域，出口顺延
        // 中间只有赋值的块也顺带纳入，但出口只放到最后一个含构造写入的块之后
        run {
            var walk = exit; var steps = 0
            while (steps++ < 8) {
                val xb = g.blocks[walk] ?: break
                if (xb.pred.size != 1 || xb.succ.size != 1) break
                val effects = xb.stmts.filter { it !is Stmt.Assign }
                if (effects.any { it !is Stmt.Store || !ownStore(it, instance) }) break
                walk = xb.succ.single()
                if (effects.isNotEmpty()) exit = walk
            }
        }

        data class Region(val blocks: Set<Long>, val handler: Long?)
        fun regionFrom(e: Long): Region? {
            val r = LinkedHashSet<Long>(); val todo = ArrayDeque(listOf(e))
            val escapes = LinkedHashSet<Long>()
            while (todo.isNotEmpty()) {
                val x = todo.removeFirst()
                if (x == exit || x in r || x in escapes) continue
                val blk = g.blocks[x] ?: return null
                if (x != e && !dominates(g, e, x)) {
                    escapes.add(x)
                    if (escapes.size > 1) return null
                    continue
                }
                r.add(x)
                todo.addAll(blk.succ)
            }
            // A shared successor is only a candidate handler. Its exception
            // object and every live state transfer are proved before rewriting.
            return Region(r, escapes.singleOrNull())
        }
        log("$tag: calls=${calls.map { "0x" + it.second.address.toString(16) + "@0x" + it.first.toString(16) }} homes=${homes.map { "0x" + it.toString(16) + "/" + g.blocks[it]?.idom?.toString(16) }} entry=0x${entry.toString(16)} exit=0x${exit.toString(16)}")
        val shape = regionFrom(entry)?.takeIf { r -> homes.all { it in r.blocks } } ?: run { log("$tag: region not single-entry or misses calls"); return null }
        var region = shape.blocks
        val handler = shape.handler
        val exits = setOfNotNull(exit, handler)
        var split = splitPoint(g, entry, region, instance) ?: run { log("$tag: entry block not separable"); return null }
        // 入口向上吸收：整块都属于 API 时，换成它的直接支配块再试
        while (split == 0) {
            val up = g.blocks.getValue(entry).idom ?: break
            if (up == entry) break
            // 向上吸收不能越过把实例调用排除在外的地方(例如循环头)
            val r2 = regionFrom(up)?.takeIf { r -> r.handler == handler && homes.all { it in r.blocks } }?.blocks ?: break
            // 给定实参用到的值在吸收进来的块里定义：不能再往上吸收
            // Entry phis remain outside the replacement too. Moving above a
            // nontrivial operand phi would absorb the branch/loop producing it.
            if (keep.any { it.block == entry }) break
            val s2 = splitPoint(g, up, r2, instance) ?: break
            if (!valid(g, r2 - up, instance, exits, tag, quiet = true, forbidIndirect = key.owner == CONCAT_OWNER)) break
            entry = up; region = r2; split = s2
        }
        log("$tag: region=${region.map { "0x" + it.toString(16) }} entry=0x${entry.toString(16)}+$split")
        if (!valid(g, region - entry, instance, exits, tag, quiet = false, forbidIndirect = key.owner == CONCAT_OWNER)) return null
        if (charStores != null && !CharPrintProof.acyclic(g, region)) {
            log("$tag: cyclic region may execute the character output repeatedly"); return null
        }

        // 入口块前半段留给用户；后半段与其余区域块整体换掉
        val entryBlock = g.blocks.getValue(entry)
        val inside = HashSet<SsaValue>()
        for (b in region) {
            val blk = g.blocks.getValue(b)
            val stmts = if (b == entry) blk.stmts.drop(split) else blk.stmts
            if (b != entry) inside.addAll(blk.phis)
            for (st in stmts) if (st is Stmt.Assign) inside.add(st.value)
        }
        // 区域外还在用的区域内值：至多一个(返回值)
        val outputs = LinkedHashSet<SsaValue>()
        // 区域外直接引用区域内调用的返回值：只能是这次调用的结果(实例调用或区域里建出的字符串)，否则不收拢
        val regionCalls = HashSet<CallSite>()
        for (b in region) { val blk = g.blocks.getValue(b); (if (b == entry) blk.stmts.drop(split) else blk.stmts).forEach { if (it is Stmt.Call) regionCalls.add(it.site) } }
        fun caught(e: Expr): Boolean = RegionExceptions.caught(e, inside, regionCalls) { site ->
            site.target?.let { binary.svmMapping().getMethodName(it) } in setOf(
                "com.oracle.svm.core.snippets.ImplicitExceptions.createNullPointerException",
                "com.oracle.svm.core.snippets.ImplicitExceptions.createOutOfBoundsException",
                "com.oracle.svm.core.snippets.ImplicitExceptions.createDivisionByZeroException",
                "com.oracle.svm.core.snippets.ImplicitExceptions.createIncompatibleClassChangeError")
        }
        if (handler != null) {
            val exception = g.blocks.getValue(handler).phis.singleOrNull { it.loc == abi.intRetLoc }
            val incoming = exception?.phiInputs?.filterKeys { it in region }?.values.orEmpty()
            // A factory result alone is not an exception-edge proof: at least
            // one incoming path must be recorded as catching an internal call.
            val hasCaughtEdge = incoming.any { RegionExceptions.caught(it, inside, regionCalls) { false } }
            if (incoming.isEmpty() || !incoming.all(::caught) || !hasCaughtEdge) {
                log("$tag: shared exit does not carry the region's exceptions"); return null
            }
        }
        val resultRefs = HashSet<CallSite>()
        var foreignRef = false
        fun scanOut(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Use && n.value in inside) outputs.add(n.value)
            if (n is Expr.CallResult && n.call in regionCalls) {
                if (n.loc == abi.intRetLoc && sig.returnType == "java.lang.String" && (n.call in instance || allocatedType(n.call) == "java.lang.String")) resultRefs.add(n.call)
                else foreignRef = true
            }
            null } }
        for ((b, blk) in g.blocks) {
            val outsideStmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
            if (b !in region) for (p in blk.phis) p.phiInputs!!.forEach { (from, e) -> if (from !in region || b in exits) scanOut(e) }
            for (st in outsideStmts) when (st) {
                is Stmt.Assign -> scanOut(st.value.def)
                is Stmt.Store -> { scanOut(st.target); scanOut(st.value) }
                is Stmt.Branch -> scanOut(st.cond)
                is Stmt.Return -> st.env.values.forEach(::scanOut)
                is Stmt.Call -> st.site.env.values.forEach { e -> scanOut(e) }
                else -> {}
            }
        }
        if (foreignRef) { log("$tag: region call result used outside"); return null }
        if (debug && resultRefs.isNotEmpty()) log("$tag: result referenced outside via ${resultRefs.map { "0x" + it.address.toString(16) }}")
        // 纯拷贝：区域内只是把区域外的值搬到别的位置，回溯到原值，不算输出
        fun passThrough(v: SsaValue, depth: Int = 0): Expr? {
            if (depth > 16) return null
            var x: Expr = Expr.Use(v); var n = 0
            while (x is Expr.Use && x.value in inside && n++ < 64) {
                val u = x.value
                x = u.def ?: u.phiInputs?.values?.distinct()?.singleOrNull() ?: run {
                    // 区域里的 phi：各入边搬运的都是区域外同一个值(如调用前后从不同栈槽、寄存器重新取出的同一个对象)
                    val each = u.phiInputs!!.values.map { e -> if (e is Expr.Use && e.value === u) null else if (e is Expr.Use && e.value in inside) passThrough(e.value, depth + 1) ?: return null else e }
                    each.filterNotNull().distinct().singleOrNull() ?: return null
                }
            }
            if (x is Expr.Use && x.value in inside) return null
            // 来源是区域里某次调用的返回值：那是区域算出来的，不是搬运区域外的值
            var fromRegionCall = false
            SsaBuilder.rewrite(x) { n -> if (n is Expr.CallResult && n.call in regionCalls || n is Expr.Caught && n.call in regionCalls) fromRegionCall = true; null }
            if (fromRegionCall) return null
            if (!references(x, inside)) return x
            // 表达式里还引用区域内的拷贝(如分配前后汇合、只剩一个入边的 phi)：逐个换成区域外的原值
            var ok = true
            val y = SsaBuilder.rewrite(x) { m -> if (m is Expr.Use && m.value in inside) (passThrough(m.value, depth + 1) ?: run { ok = false; m }) else null }
            return if (ok && !references(y, inside)) y else null
        }
        // 调用现场里残留的寄存器值不算输出：只有签名里的实参才会被取出，届时再核
        // 各路径的结果(实例调用、区域里建出的字符串)只在出口 phi 汇合：由出口 phi 统一换成调用结果，不另算输出
        fun resultValued(v: SsaValue): Boolean {
            var cur: Expr = Expr.Use(v)
            repeat(64) { val u = cur; if (u is Expr.Use && u.value in inside) cur = u.value.def ?: u.value.phiInputs?.values?.distinct()?.singleOrNull() ?: return false }
            val r = cur as? Expr.CallResult ?: return false
            return r.loc == abi.intRetLoc && sig.returnType == "java.lang.String" && r.call in regionCalls &&
                (r.call in instance || allocatedType(r.call) == "java.lang.String")
        }
        fun onlyExitPhis(v: SsaValue): Boolean {
            var other = false
            fun scan(e: Expr?) { if (e != null && !other) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value === v) other = true; null } }
            for ((b, blk) in g.blocks) {
                val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
                if (b !in region) for (p in blk.phis) p.phiInputs!!.forEach { (from, e) -> if (!(b in exits && from in region)) scan(e) }
                for (st in stmts) when (st) {
                    is Stmt.Assign -> scan(st.value.def)
                    is Stmt.Store -> { scan(st.target); scan(st.value) }
                    is Stmt.Branch -> scan(st.cond)
                    is Stmt.Return -> st.env.values.forEach(::scan)
                    // 直接当调用的实参(如 print(结果))也是出口之外的使用
                    is Stmt.Call -> { (argLocs(st.site) ?: abi.allJavaParamLocs).forEach { scan(st.site.env[it]) }; scan(st.site.indirect) }
                    else -> {}
                }
            }
            return !other
        }
        fun isClobberedXmmScratch(v: SsaValue): Boolean {
            if (sig.returnType in setOf("float", "double")) return false
            val cr = v.def as? Expr.CallResult ?: return false
            val reg = cr.loc as? Loc.Reg ?: return false
            return cr.call in regionCalls && reg.name.startsWith("xmm")
        }
        val realOutputs = outputs.filter { v -> v.loc != Loc.Flags && passThrough(v) == null && usedOutsideReally(g, v, region, entry, split) &&
            !((resultValued(v) || isClobberedXmmScratch(v) || handler != null && caught(Expr.Use(v))) && onlyExitPhis(v)) }
        if (sig.returnType == "void" && realOutputs.isNotEmpty()) { log("$tag: void API with outputs ${realOutputs.map { it.name }}"); return null }
        val scalarEncode: ScalarReplacedEncode? =
            if (key.owner == CONCAT_OWNER && sig.returnType == "java.lang.String" && resultRefs.isEmpty() &&
                (realOutputs.size > 1 || (realOutputs.size == 1 && !resultValued(realOutputs.single())))
            ) {
                detectScalarReplacedStringEncode(
                    g, region, entry, split, exit, inside, regionCalls, instance, realOutputs,
                    ::passThrough, ::isClobberedXmmScratch, tag
                )
            } else null
        val resultValue0 = if (scalarEncode != null) null else realOutputs.singleOrNull()
        if (debug) log("$tag: outputs=${outputs.map { it.name }} real=${realOutputs.map { it.name }} resultRefs=${resultRefs.size} scalarEncode=${scalarEncode != null}")
        if (realOutputs.size > 1 && scalarEncode == null) {
            if (debug) for (v in realOutputs) for ((b, blk) in g.blocks) {
                if (b in region && b != entry) continue
                for (p in blk.phis) if (p.phiInputs!!.values.any { references(it, setOf(v)) }) log("$tag: output ${v.name} (${v.def ?: "phi"}) used by phi ${p.name}@0x${b.toString(16)} = $p")
                for (st in blk.stmts) if (st !is Stmt.Assign && st.toString().contains("${v.name}")) log("$tag: output ${v.name} used by $st")
                for (st in blk.stmts) if (st is Stmt.Assign && st.value.def?.let { references(it, setOf(v)) } == true) log("$tag: output ${v.name} used by ${st.value}@0x${b.toString(16)}")
            }
            log("$tag: several outputs ${realOutputs.map { it.name }}"); return null
        }

        // For `String(recipe)` concat operands, an in-region phi `phi(nonNull: x, nullArm: "null")` is the
        // inlined JLS §15.18.1 `StringConcatHelper.stringOf(x)` null-to-"null" conversion; its true concat
        // operand is the pre-region `x`.
        fun unwrapConcatNullPhi(e: Expr): Expr? {
            if (key.owner != CONCAT_OWNER) return null
            val u = e as? Expr.Use ?: return null
            if (u.value !in inside || u.value.def != null) return null
            val ins = u.value.phiInputs?.values.orEmpty()
            if (ins.size < 2) return null
            fun isNullStringLiteral(x: Expr): Boolean {
                var cur = x; var hops = 0
                while (hops++ < 16) {
                    val u0 = cur as? Expr.Use ?: break
                    cur = u0.value.def ?: break
                }
                val bin = cur as? Expr.Binary ?: return false
                if (bin.op != BinOp.ADD) return false
                val off = when {
                    bin.a is Expr.Entry && (bin.a as Expr.Entry).loc == abi.heapBaseLoc -> (bin.b as? Expr.Const)?.value
                    bin.b is Expr.Entry && (bin.b as Expr.Entry).loc == abi.heapBaseLoc -> (bin.a as? Expr.Const)?.value
                    else -> null
                } ?: return false
                val s = try {
                    (binary.getInstanceFromHeap(off)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                } catch (_: Throwable) { null }
                return s == "null"
            }
            val nonNullArms = ins.filter { !isNullStringLiteral(it) }
            if (nonNullArms.isEmpty() || nonNullArms.size == ins.size) return null
            val resolved = nonNullArms.map { arm ->
                if (arm is Expr.Use && arm.value in inside) passThrough(arm.value) ?: return null else arm
            }.distinct()
            return resolved.singleOrNull()?.takeUnless { references(it, inside) }
        }
        // 实参：给定的实参里区域内的纯拷贝回溯到区域外的原值；仍引用区域内的值就不行(区域会被整体换掉)
        val allLiveVals = lazy { g.values.toSet() }
        val given = operandOrigins?.map { a ->
            SsaBuilder.rewrite(a) { n ->
                when {
                    n is Expr.Use && n.value in inside -> passThrough(n.value) ?: unwrapConcatNullPhi(n)
                    n is Expr.Use && n.value.block !in g.blocks && n.value.def != null && !references(n.value.def!!, allLiveVals.value) -> n.value.def
                    else -> null
                }
            }
        }
        val args = given?.takeIf { it.none { a -> references(a, inside) } } ?: if (given != null) { log("$tag: operands defined inside the region ${given}"); return null }
            else arguments(g, sig, region, entry, split, inside, tag) ?: return null

        // 预检(改写之前)：出口处区域外真正用到的 phi，各路径带出的值必须相同，或都是这次调用的结果；
        // 否则不是一次调用能表达的，不收拢(可能还要先合并复制的尾部)
        run {
            val live = liveOutside(g, region, entry, split).second
            val results = HashMap<SsaValue, Boolean>()
            fun isResult(e: Expr): Boolean {
                var x = e; var n = 0
                while (n++ < 64) {
                    val u = x as? Expr.Use ?: break
                    if (u.value !in inside) break
                    if (u.value === resultValue0) return true
                    val d = u.value.def
                    if (d == null) {
                        results[u.value]?.let { return it }
                        results[u.value] = true
                        return u.value.phiInputs!!.values.all(::isResult).also { results[u.value] = it }
                    }
                    x = d
                }
                val r = x as? Expr.CallResult ?: return false
                if (r.loc != abi.intRetLoc) return false
                return r.call in instance || sig.returnType == "java.lang.String" && allocatedType(r.call) == "java.lang.String" &&
                    g.blocks.any { (b, blk) -> b in region && blk.stmts.any { it is Stmt.Call && it.site === r.call } }
            }
            for (p in g.blocks.getValue(exit).phis) {
                if (p !in live) continue
                if (scalarEncode != null && p in scalarEncode.absorbedExitPhis) continue
                val fromRegion = p.phiInputs!!.filterKeys { it in region }.values
                if (fromRegion.isEmpty()) continue
                if (sig.returnType != "void" && fromRegion.all(::isResult)) continue
                if (sig.returnType !in setOf("float", "double") && (p.loc as? Loc.Reg)?.name?.startsWith("xmm") == true &&
                    fromRegion.all { e -> (e as? Expr.Use)?.value?.let(::isClobberedXmmScratch) == true }
                ) continue
                val mapped = fromRegion.map { e -> canonWidths(if (e is Expr.Use && e.value in inside) passThrough(e.value) ?: e else e) }.distinct()
                if (mapped.size == 1 && !references(mapped.single(), inside - listOfNotNull(resultValue0).toSet())) continue
                log("$tag: live exit phi ${p.name} differs across the region: $p mapped=$mapped"); return null
            }
        }

        // The handler may be shared with calls outside this region. Preserve
        // those edges and prove a single state for the replacement's new edge.
        val exceptionTransfers = LinkedHashMap<SsaValue, Expr?>()
        if (handler != null) {
            val live = liveOutside(g, region, entry, split).second
            for (p in g.blocks.getValue(handler).phis) {
                val incoming = p.phiInputs!!.filterKeys { it in region }.values
                if (incoming.isEmpty()) continue
                if (incoming.all(::caught)) { exceptionTransfers[p] = null; continue }
                val mapped = incoming.map { e -> canonWidths(if (e is Expr.Use && e.value in inside) passThrough(e.value) ?: e else e) }.distinct()
                val value = mapped.singleOrNull()?.takeUnless { references(it, inside) }
                if (value == null && p in live) { log("$tag: live exception phi ${p.name} differs: $mapped"); return null }
                exceptionTransfers[p] = value ?: Expr.Unknown("dead exception-region value", p.width)
            }
        }

        // 改写
        val site = CallSite(calls.first().second.site.address, null, null)
        site.env = emptyMap()
        site.handlers = setOfNotNull(handler)
        val call = CorePipeline.ResolvedCall(sig, args, site, null)
        val blocks = LinkedHashMap<Long, SsaBlock>()
        val resultValue = if (scalarEncode != null) null else realOutputs.singleOrNull()
        var scalarConcatVal: SsaValue? = null
        for ((b, old) in g.blocks) {
            if (b in region && b != entry) continue
            val nb = SsaBlock(old.start, old.instructions)
            nb.idom = old.idom?.let { if (it in region && it != entry) entry else it }
            nb.phis.addAll(old.phis)
            if (b == entry) {
                nb.stmts.addAll(old.stmts.take(split))
                nb.stmts.add(Stmt.Call(site.address, site))
                if (resultValue != null) {
                    // 返回值：原值改由这次调用定义
                    resultValue.def = Expr.CallResult(site, abi.intRetLoc, resultValue.width)
                    // 结果值原来可能是各路径结果汇合的 phi：现在由这次调用定义，在入口块里
                    resultValue.phiInputs = null; resultValue.block = entry
                    nb.stmts.add(Stmt.Assign(resultValue))
                } else if (scalarEncode != null) {
                    val cv = SsaValue(g.values.maxOf { it.id } + 1, abi.intRetLoc, 8, entry, site.address).also { v ->
                        v.def = Expr.CallResult(site, abi.intRetLoc, 8)
                        v.live = true
                    }
                    scalarConcatVal = cv
                    nb.stmts.add(Stmt.Assign(cv))
                }
                nb.succ.add(exit)
                handler?.let(nb.succ::add)
            } else {
                nb.stmts.addAll(old.stmts); nb.succ.addAll(old.succ)
            }
            blocks[b] = nb
        }
        for (b in blocks.values) for (s in b.succ) blocks[s]?.pred?.add(b.start)
        val exitBlock = blocks.getValue(exit)
        fun through(e: Expr): Expr = if (e is Expr.Use && e.value in inside && e.value !== resultValue) passThrough(e.value) ?: e else e
        // 区域外对纯拷贝的使用改成原值
        val copies = inside.filter { it !== resultValue && passThrough(it) != null }.associateWith { passThrough(it)!! }
        fun sub(e: Expr) = SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value in copies) copies.getValue(n.value) else null }
        for ((b, blk) in blocks) {
            if (b != entry) for (p in blk.phis) p.phiInputs!!.replaceAll { from, e -> if (from in region && b != exit) e else sub(e) }
            blk.stmts.replaceAll { st -> when (st) {
                is Stmt.Store -> st.copy(target = sub(st.target), value = sub(st.value))
                is Stmt.Branch -> st.copy(cond = sub(st.cond))
                is Stmt.Return -> st.copy(env = st.env.mapValues { sub(it.value) })
                is Stmt.Call -> { st.site.env = st.site.env.mapValues { sub(it.value) }; st }
                else -> st
            } }
        }
        for (v in g.values) if (v.block !in region || v.block == entry) { v.def = v.def?.let { if (v in inside) it else sub(it) } }
        // 区域各条路径各自产生结果(正常路径的 newString、快路径的 new String(...))，在出口的 phi 汇合：这个 phi 就是调用结果
        val seenResults = HashMap<SsaValue, Boolean>()
        fun regionResult(e: Expr): Boolean {
            var x = e; var n = 0
            while (n++ < 64) {
                val u = x as? Expr.Use ?: break
                if (u.value !in inside) break
                val d = u.value.def
                // phi：各入边都是结果。查过的用上次的结论(前面别的出口 phi 已查过它)；正在查的(环路)先按是
                if (d == null) {
                    seenResults[u.value]?.let { return it }
                    seenResults[u.value] = true
                    return u.value.phiInputs!!.values.all(::regionResult).also { seenResults[u.value] = it }
                }
                x = d
            }
            val r = x as? Expr.CallResult ?: return false
            if (r.loc != abi.intRetLoc) return false
            // 区域里分配出来、由区域逐字段填好的字符串(newString 整段内联时)：也是这次拼接的结果
            return r.call in instance || sig.returnType == "java.lang.String" && allocatedType(r.call) == "java.lang.String" && calls.none { it.second.site === r.call } &&
                g.blocks.any { (b, blk) -> b in region && blk.stmts.any { it is Stmt.Call && it.site === r.call } }
        }
        // 出口 phi 汇合的是调用结果：结果先落在入口块里的一个值上(调用结果总要有个值承接，不能嵌进表达式)
        var values = if (scalarConcatVal != null) g.values + scalarConcatVal!! else g.values
        var phiResult: SsaValue? = scalarConcatVal
        fun resultUse(width: Int): Expr {
            val r = phiResult ?: SsaValue(values.maxOf { it.id } + 1, abi.intRetLoc, 8, entry, site.address).also { v ->
                v.def = Expr.CallResult(site, abi.intRetLoc, 8); v.live = true
                blocks.getValue(entry).stmts.add(Stmt.Assign(v)); values = values + v; phiResult = v
            }
            return if (width == 8) Expr.Use(r) else Expr.Trunc(Expr.Use(r), width)
        }
        for (p in exitBlock.phis) {
            val fromRegion = p.phiInputs!!.filterKeys { it in region }.mapValues { through(it.value) }
            if (fromRegion.isEmpty()) continue
            if (scalarEncode != null && p in scalarEncode.absorbedExitPhis) {
                p.phiInputs!!.keys.removeAll(region)
                p.phiInputs!![entry] = Expr.Unknown("scalar-replaced concat component", p.width)
                continue
            }
            // 各条路径的结果(或已改由调用定义的结果值)在出口汇合：就是调用结果
            if (sig.returnType != "void" && fromRegion.values.all { e -> regionResult(e) || resultValue != null && e is Expr.Use && e.value === resultValue }) {
                p.phiInputs!!.keys.removeAll(region)
                p.phiInputs!![entry] = if (resultValue != null) Expr.Use(resultValue) else resultUse(p.width); continue
            }
            val distinct = fromRegion.values.map(::canonWidths).distinct()
            val single = distinct.singleOrNull()
            val ok = single != null && !references(single, inside - listOfNotNull(resultValue).toSet())
            if (!ok) {
                if (p.loc == Loc.Flags || p.width == 0) { p.phiInputs!!.keys.removeAll(region); p.phiInputs!![entry] = Expr.Unknown("flags", 0); continue }
                log("$tag: exit phi ${p.name} differs: ${fromRegion.entries.joinToString { "0x" + it.key.toString(16) + ":" + it.value + "=" + ((it.value as? Expr.Use)?.value?.def ?: "phi") }}")
                p.phiInputs!!.keys.removeAll(region); p.phiInputs!![entry] = Expr.Unknown("differs across API region", p.width); continue
            }
            p.phiInputs!!.keys.removeAll(region); p.phiInputs!![entry] = single!!
        }
        for ((p, value) in exceptionTransfers) {
            p.phiInputs!!.keys.removeAll(region)
            p.phiInputs!![entry] = value ?: Expr.Caught(site)
        }
        // 区域外直接引用的结果(区域里调用的返回值)：换成这次调用的结果
        if (resultRefs.isNotEmpty()) {
            val r: Expr = resultValue?.let { Expr.Use(it) } ?: resultUse(8)
            fun subRef(e: Expr) = SsaBuilder.rewrite(e) { n -> if (n is Expr.CallResult && n.call in resultRefs) (if (n.width == 8) r else Expr.Trunc(r, n.width)) else null }
            for ((b, blk) in blocks) {
                if (b == entry) continue
                for (p in blk.phis) p.phiInputs!!.replaceAll { _, e -> subRef(e) }
                for (st in blk.stmts) if (st is Stmt.Assign) st.value.def = st.value.def?.let(::subRef)
                blk.stmts.replaceAll { st -> when (st) {
                    is Stmt.Store -> st.copy(target = subRef(st.target), value = subRef(st.value))
                    is Stmt.Branch -> st.copy(cond = subRef(st.cond))
                    is Stmt.Return -> st.copy(env = st.env.mapValues { subRef(it.value) })
                    is Stmt.Call -> { st.site.env = st.site.env.mapValues { subRef(it.value) }; st }
                    else -> st
                } }
            }
        }
        val extraCalls = ArrayList<CorePipeline.ResolvedCall>()
        if (scalarEncode != null) {
            val cVal = scalarConcatVal!!
            val oldEncodeSite = scalarEncode.encodeStmt.site
            val synthEncodeSite = CallSite(scalarEncode.encodeStmt.address, null, null).apply {
                env = emptyMap()
                handlers = oldEncodeSite.handlers
            }
            val getBytesArgs = if (scalarEncode.charsetExpr == null) {
                listOf(Expr.Use(cVal))
            } else {
                listOf(Expr.Use(cVal), sub(scalarEncode.charsetExpr))
            }
            extraCalls.add(CorePipeline.ResolvedCall(scalarEncode.getBytesSig, getBytesArgs, synthEncodeSite, null))
            val encBlk = blocks.getValue(scalarEncode.encodeBlock)
            val encIdx = encBlk.stmts.indexOfFirst { it === scalarEncode.encodeStmt }
            encBlk.stmts[encIdx] = Stmt.Call(synthEncodeSite.address, synthEncodeSite)
            fun subEncodeSite(e: Expr): Expr = SsaBuilder.rewrite(e) { n ->
                when {
                    n is Expr.CallResult && n.call === oldEncodeSite -> n.copy(call = synthEncodeSite)
                    n is Expr.Caught && n.call === oldEncodeSite -> Expr.Caught(synthEncodeSite)
                    else -> null
                }
            }
            for (v in values) v.def = v.def?.let(::subEncodeSite)
            for (blk in blocks.values) {
                for (p in blk.phis) p.phiInputs?.replaceAll { _, e -> subEncodeSite(e) }
                blk.stmts.replaceAll { st ->
                    when (st) {
                        is Stmt.Store -> st.copy(target = subEncodeSite(st.target), value = subEncodeSite(st.value))
                        is Stmt.Branch -> st.copy(cond = subEncodeSite(st.cond))
                        is Stmt.Return -> st.copy(env = st.env.mapValues { subEncodeSite(it.value) })
                        is Stmt.Call -> {
                            st.site.env = st.site.env.mapValues { subEncodeSite(it.value) }
                            st.site.indirect = st.site.indirect?.let(::subEncodeSite)
                            st
                        }
                        is Stmt.Intrinsic -> st.copy(args = st.args.map(::subEncodeSite))
                        else -> st
                    }
                }
            }
        }
        // 调用现场残留的区域内值换成未知(若被当作实参取出会报错回退)
        val deadVals = inside - listOfNotNull(resultValue).toSet() +
            (scalarEncode?.let { it.absorbedExitPhis + it.copyChainVals } ?: emptySet())
        for (b in blocks.values) for (st in b.stmts) if (st is Stmt.Call) st.site.env = st.site.env.mapValues { (_, e) ->
            if (references(e, deadVals)) Expr.Unknown("API region value", e.width) else e
        }
        log("$tag: collapsed ${region.size} blocks at 0x${entry.toString(16)}+$split → ${sig.owner}.${sig.name}${sig.descriptor} args=$args" +
            if (scalarEncode != null) " + ${scalarEncode.getBytesSig.owner}.${scalarEncode.getBytesSig.name}${scalarEncode.getBytesSig.descriptor}" else "")
        return CollapseOutcome(SsaFunction(g.entry, blocks, values, g.unsupported, g.abi), listOf(call) + extraCalls)
    }

    /**
     * Proves a scalar-replaced `String(recipe)` concat whose live exit components `(coder, value)`
     * feed exclusively a single `java.lang.String.encode(Charset, byte, byte[])` call inlined from
     * `java.lang.String.getBytes(Charset)` or `java.lang.String.getBytes()`.
     * Strictly binary + JDK bytecode proved; fails closed if any component escapes elsewhere.
     */
    private fun detectScalarReplacedStringEncode(
        g: SsaFunction,
        region: Set<Long>,
        entry: Long,
        split: Int,
        exit: Long,
        inside: Set<SsaValue>,
        regionCalls: Set<CallSite>,
        instance: Set<CallSite>,
        realOutputs: List<SsaValue>,
        passThrough: (SsaValue) -> Expr?,
        isClobberedXmmScratch: (SsaValue) -> Boolean,
        tag: String,
    ): ScalarReplacedEncode? {
        val proof = stringGetBytesProof(binary) ?: return null
        val live = liveOutside(g, region, entry, split).second

        // 1. Identify all live exit PHIs at `exit` that actually carry region-computed values.
        val liveRegionExitPhis = LinkedHashSet<SsaValue>()
        for (p in g.blocks.getValue(exit).phis) {
            if (p !in live) continue
            val fromRegion = p.phiInputs!!.filterKeys { it in region }.values
            if (fromRegion.isEmpty()) continue
            if (p.loc == Loc.Flags || p.width == 0) continue
            if ((p.loc as? Loc.Reg)?.name?.startsWith("xmm") == true &&
                fromRegion.all { e -> (e as? Expr.Use)?.value?.let(isClobberedXmmScratch) == true }
            ) continue
            val mapped = fromRegion.map { e -> canonWidths(if (e is Expr.Use && e.value in inside) passThrough(e.value) ?: e else e) }.distinct()
            if (mapped.size == 1 && !references(mapped.single(), inside)) continue
            // Fail closed if this exit PHI also merges non-region paths.
            if (!p.phiInputs!!.keys.all { it in region }) return null
            liveRegionExitPhis.add(p)
        }

        // 2. Partition `realOutputs` into those feeding `liveRegionExitPhis` vs direct live outside uses.
        val directOutputs = LinkedHashSet<SsaValue>()
        for (v in realOutputs) {
            val vSet = setOf(v)
            val usedByLiveExitPhi = liveRegionExitPhis.any { p ->
                p.phiInputs!!.any { (from, e) -> from in region && references(e, vSet) }
            }
            var hasLiveNonExitPhiUse = false
            for ((b, blk) in g.blocks) {
                val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
                if (b !in region) {
                    for (p in blk.phis) {
                        if (p !in live) continue
                        for ((from, e) in p.phiInputs!!) {
                            if (b == exit && from in region) continue
                            if (references(e, vSet)) { hasLiveNonExitPhiUse = true; break }
                        }
                        if (hasLiveNonExitPhiUse) break
                    }
                }
                if (hasLiveNonExitPhiUse) break
                for (st in stmts) {
                    val usesV = when (st) {
                        is Stmt.Assign -> st.value in live && st.value.def?.let { references(it, vSet) } == true
                        is Stmt.Store -> references(st.target, vSet) || references(st.value, vSet)
                        is Stmt.Branch -> references(st.cond, vSet)
                        is Stmt.Return -> st.env.values.any { references(it, vSet) }
                        is Stmt.Intrinsic -> st.args.any { references(it, vSet) }
                        is Stmt.Call -> (argLocs(st.site) ?: abi.allJavaParamLocs).any { loc ->
                            st.site.env[loc]?.let { references(it, vSet) } == true
                        } || st.site.indirect?.let { references(it, vSet) } == true
                        else -> false
                    }
                    if (usesV) { hasLiveNonExitPhiUse = true; break }
                }
                if (hasLiveNonExitPhiUse) break
            }
            if (hasLiveNonExitPhiUse && usedByLiveExitPhi) return null
            if (hasLiveNonExitPhiUse) directOutputs.add(v)
            else if (!usedByLiveExitPhi) return null
        }

        val boundaryValues = LinkedHashSet<SsaValue>().apply {
            addAll(liveRegionExitPhis)
            addAll(directOutputs)
        }
        if (boundaryValues.isEmpty() || boundaryValues.size > 2) return null

        // 3. Verify EVERY live outside use of each boundary value is exclusively as `(coder, value)`
        //    argument of a single `java.lang.String.encode(Charset, byte, byte[])` call.
        fun isPureCopyOf(e: Expr, allowed: Set<SsaValue>): Boolean {
            var cur = e
            repeat(16) {
                cur = when (val c = cur) {
                    is Expr.Trunc -> c.a
                    is Expr.Ext -> c.a
                    is Expr.Use -> return c.value in allowed
                    else -> return false
                }
            }
            return false
        }

        val allChainVals = LinkedHashSet<SsaValue>()
        val bvToUse = LinkedHashMap<SsaValue, EncodeUse>()

        for (bv in boundaryValues) {
            val chain = LinkedHashSet<SsaValue>().apply { add(bv) }
            var changed = true
            while (changed) {
                changed = false
                for ((b, blk) in g.blocks) {
                    val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
                    for (st in stmts) {
                        if (st !is Stmt.Assign) continue
                        val u = st.value
                        if (u !in live || u in chain) continue
                        val d = u.def ?: continue
                        if (!references(d, chain)) continue
                        if (!isPureCopyOf(d, chain)) return null
                        chain.add(u)
                        changed = true
                    }
                }
            }
            allChainVals.addAll(chain)

            val uses = ArrayList<EncodeUse>()
            for ((b, blk) in g.blocks) {
                if (b !in region) {
                    for (p in blk.phis) {
                        if (p !in live) continue
                        for ((from, e) in p.phiInputs!!) {
                            if (b == exit && from in region && bv in inside) continue
                            if (references(e, chain)) return null
                        }
                    }
                }
                val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
                for (st in stmts) when (st) {
                    is Stmt.Assign -> Unit // already checked above
                    is Stmt.Store -> if (references(st.target, chain) || references(st.value, chain)) return null
                    is Stmt.Branch -> if (references(st.cond, chain)) return null
                    is Stmt.Return -> if (st.env.values.any { references(it, chain) }) return null
                    is Stmt.Intrinsic -> if (st.args.any { references(it, chain) }) return null
                    is Stmt.Call -> {
                        if (st.site.indirect?.let { references(it, chain) } == true) return null
                        val isStringEncode = st.site.target?.let { binary.svmMapping().getMethodName(it) } == "java.lang.String.encode"
                        val locs = if (isStringEncode) {
                            listOf(abi.intArg(0), abi.intArg(1), abi.intArg(2))
                        } else {
                            argLocs(st.site) ?: abi.allJavaParamLocs
                        }
                        for (loc in locs) {
                            val argExpr = st.site.env[loc] ?: continue
                            if (!references(argExpr, chain)) continue
                            if (!isStringEncode) return null
                            if (loc != abi.intArg(1) && loc != abi.intArg(2)) return null
                            if (!isPureCopyOf(argExpr, chain)) return null
                            uses.add(EncodeUse(b, st, loc))
                        }
                    }
                    else -> Unit
                }
            }
            val singleUse = uses.singleOrNull() ?: return null
            bvToUse[bv] = singleUse
        }

        // All boundary values must feed the exact same `String.encode` call dominated by `exit`.
        val encodeBlock = bvToUse.values.map { it.block }.distinct().singleOrNull() ?: return null
        val encodeStmt = bvToUse.values.map { it.stmt }.distinct().singleOrNull() ?: return null
        if (encodeBlock in region || (encodeBlock != exit && !dominates(g, exit, encodeBlock))) return null

        val valueBoundary = bvToUse.entries.singleOrNull { it.value.loc == abi.intArg(2) }?.key ?: return null
        val coderBoundary = bvToUse.entries.singleOrNull { it.value.loc == abi.intArg(1) }?.key
        if (coderBoundary != null && coderBoundary === valueBoundary) return null
        if (coderBoundary == null && boundaryValues.size != 1) return null

        // 4. Verify `String.encode`'s inline stack carries `java.lang.String.getBytes` matching JDK bytecode proof.
        val encStack = binary.svmMapping().getInlineStack(encodeStmt.address + callSize)
            ?: binary.svmMapping().getInlineStack(encodeStmt.address)
            ?: return null
        val gbFrame = encStack.firstOrNull { it.className == "java.lang.String" && it.methodName == "getBytes" } ?: return null
        if (!proof.charsetVerified && !proof.noArgVerified) return null

        // 5. Distinguish `getBytes()` vs `getBytes(Charset)` using arg0 (`Charset.defaultCharset()` static field load /
        //    call vs explicit `Charset` arg), using host JDK `noArgLines`/`charsetLines` only as tie-breaker when lines match.
        val rawCharset = encodeStmt.site.env[abi.intArg(0)] ?: return null
        val resolvedCharset = SsaBuilder.rewrite(rawCharset) { n ->
            if (n is Expr.Use && n.value in inside) passThrough(n.value) else null
        }
        fun unwrapCharsetExpr(x0: Expr): Expr {
            var x = x0
            var hops = 0
            while (hops++ < 16) {
                x = when (val cx = x) {
                    is Expr.Use -> cx.value.def ?: return cx
                    is Expr.Ext -> cx.a
                    is Expr.Trunc -> cx.a
                    else -> return cx
                }
            }
            return x
        }
        fun isDefaultCharsetArg(e: Expr, seen: MutableSet<SsaValue> = HashSet()): Boolean {
            var cur = e
            var hops = 0
            while (hops++ < 24) {
                cur = when (val c = cur) {
                    is Expr.Use -> {
                        val v = c.value
                        if (!seen.add(v)) return false
                        if (v.def != null) v.def!!
                        else if (v.isPhi) {
                            val arms = v.phiInputs?.values?.filter { !(it is Expr.Use && it.value === v) }.orEmpty()
                            return arms.isNotEmpty() && arms.all { isDefaultCharsetArg(it, HashSet(seen)) }
                        } else return false
                    }
                    is Expr.Ext -> c.a
                    is Expr.Trunc -> c.a
                    else -> break
                }
            }
            val finalCur = cur
            if (finalCur is Expr.CallResult && finalCur.loc == abi.intRetLoc) {
                val callee = finalCur.call.target?.let { binary.svmMapping().getMethodName(it) }
                if (callee == "java.nio.charset.Charset.defaultCharset") return true
            }
            // Inlined `Charset.defaultCharset()` static field load: `r14 + (zext(load4[r14 + staticOff]) << 3)`
            val add = finalCur as? Expr.Binary ?: return false
            if (add.op != BinOp.ADD) return false
            val a = unwrapCharsetExpr(add.a)
            val b = unwrapCharsetExpr(add.b)
            val scaled = when {
                a == Expr.Entry(abi.heapBaseLoc, 8) -> b
                b == Expr.Entry(abi.heapBaseLoc, 8) -> a
                else -> return false
            } as? Expr.Binary ?: return false
            val comp = when {
                scaled.op == BinOp.SHL && (unwrapCharsetExpr(scaled.b) as? Expr.Const)?.value == 3L -> scaled.a
                scaled.op == BinOp.MUL && (unwrapCharsetExpr(scaled.b) as? Expr.Const)?.value == 8L -> scaled.a
                scaled.op == BinOp.MUL && (unwrapCharsetExpr(scaled.a) as? Expr.Const)?.value == 8L -> scaled.b
                else -> return false
            }
            val ld = unwrapCharsetExpr(comp) as? Expr.Load ?: return false
            if (ld.width != 4) return false
            val ldAddr = unwrapCharsetExpr(ld.address) as? Expr.Binary ?: return false
            if (ldAddr.op != BinOp.ADD) return false
            val la = unwrapCharsetExpr(ldAddr.a)
            val lb = unwrapCharsetExpr(ldAddr.b)
            val staticOff = when {
                la == Expr.Entry(abi.heapBaseLoc, 8) -> (lb as? Expr.Const)?.value
                lb == Expr.Entry(abi.heapBaseLoc, 8) -> (la as? Expr.Const)?.value
                else -> null
            } ?: return false
            val sf = StaticFields.of(binary).locate(staticOff, 4) ?: return false
            if (sf.kind != StaticFields.Kind.OBJECT) return false
            val targetOff = try { (binary.readIntFromHeap(staticOff).toLong() and 0xFFFF_FFFFL) shl 3 } catch (_: Throwable) { 0L }
            if (targetOff == 0L) return true
            val cls = try { binary.heapObjectClassName(targetOff) } catch (_: Throwable) { null } ?: return false
            return Hubs.of(binary).isSubtype(cls, "java.nio.charset.Charset")
        }
        val gbLine = gbFrame.sourceLineNumber
        val lineMatchesNoArg = proof.noArgVerified && gbLine > 0 && gbLine in proof.noArgLines && gbLine !in proof.charsetLines
        val lineMatchesCharset = proof.charsetVerified && gbLine > 0 && gbLine in proof.charsetLines && gbLine !in proof.noArgLines
        val isNoArg = when {
            lineMatchesNoArg -> true
            lineMatchesCharset -> false
            proof.noArgVerified && isDefaultCharsetArg(resolvedCharset) -> true
            proof.charsetVerified -> false
            else -> return null
        }
        val charsetExpr: Expr? = if (isNoArg) {
            null
        } else {
            if (references(resolvedCharset, inside) || references(resolvedCharset, allChainVals)) return null
            resolvedCharset
        }

        // 6. Prove per-predecessor `(coder, value)` provenance inside the concat region.
        fun resolveInside(e: Expr): Expr {
            var cur = e
            repeat(64) {
                val u = cur as? Expr.Use ?: return cur
                cur = u.value.def ?: return cur
            }
            return cur
        }
        fun peelCasts(e: Expr): Expr {
            var cur = resolveInside(e)
            repeat(16) {
                cur = when (val c = cur) {
                    is Expr.Ext -> resolveInside(c.a)
                    is Expr.Trunc -> resolveInside(c.a)
                    else -> return cur
                }
            }
            return cur
        }
        fun extractAddOffset(addr: Expr, expectedOff: Long): Expr? {
            val x = resolveInside(addr) as? Expr.Binary ?: return null
            if (x.op != BinOp.ADD) return null
            val a = resolveInside(x.a)
            val b = resolveInside(x.b)
            return when {
                (b as? Expr.Const)?.value == expectedOff -> a
                (a as? Expr.Const)?.value == expectedOff -> b
                else -> null
            }
        }
        fun extractStringFromValueLoad(e: Expr): Expr? {
            val add = peelCasts(e) as? Expr.Binary ?: return null
            if (add.op != BinOp.ADD) return null
            val a = resolveInside(add.a)
            val b = resolveInside(add.b)
            val scaled = when {
                a == Expr.Entry(abi.heapBaseLoc, 8) -> peelCasts(b)
                b == Expr.Entry(abi.heapBaseLoc, 8) -> peelCasts(a)
                else -> return null
            } as? Expr.Binary ?: return null
            val comp = when {
                scaled.op == BinOp.SHL && (resolveInside(scaled.b) as? Expr.Const)?.value == 3L -> scaled.a
                scaled.op == BinOp.MUL && (resolveInside(scaled.b) as? Expr.Const)?.value == 8L -> scaled.a
                scaled.op == BinOp.MUL && (resolveInside(scaled.a) as? Expr.Const)?.value == 8L -> scaled.b
                else -> return null
            }
            val ld = peelCasts(comp) as? Expr.Load ?: return null
            if (ld.width != 4) return null
            return extractAddOffset(ld.address, proof.valueOff)
        }
        fun extractStringFromCoderLoad(e: Expr): Expr? {
            val ld = peelCasts(e) as? Expr.Load ?: return null
            if (ld.width != 1) return null
            return extractAddOffset(ld.address, proof.coderOff)
        }
        fun isHeapByteArrayConst(e: Expr): Boolean {
            val add = peelCasts(e) as? Expr.Binary ?: return false
            if (add.op != BinOp.ADD) return false
            val a = resolveInside(add.a)
            val b = resolveInside(add.b)
            val off = when {
                a == Expr.Entry(abi.heapBaseLoc, 8) -> (b as? Expr.Const)?.value
                b == Expr.Entry(abi.heapBaseLoc, 8) -> (a as? Expr.Const)?.value
                else -> null
            } ?: return false
            return try { binary.heapObjectClassName(off) == "[B" } catch (_: Throwable) { false }
        }
        fun isFreshByteArray(e: Expr, memo: HashMap<SsaValue, Boolean> = HashMap()): Boolean {
            val x = resolveInside(e)
            if (x is Expr.Use) {
                val v = x.value
                if (!v.isPhi) return false
                memo[v]?.let { return it }
                memo[v] = true
                val ins = v.phiInputs?.values?.filter { !(it is Expr.Use && it.value === v) }.orEmpty()
                val ok = ins.isNotEmpty() && ins.all { isFreshByteArray(it, memo) }
                memo[v] = ok
                return ok
            }
            if (x is Expr.CallResult && x.loc == abi.intRetLoc && x.call in regionCalls) {
                if (allocatedType(x.call) == "byte[]") return true
                val sigAt = x.call.target?.let { Signatures.at(binary, it) }
                if (sigAt != null && sigAt.returnType == "byte[]") return true
                val calleeName = x.call.target?.let { binary.svmMapping().getMethodName(it) }.orEmpty()
                if (x.call in instance && calleeName.endsWith(".newArray")) return true
                return false
            }
            if (x is Expr.Load && x.width == 8) {
                val a = resolveInside(x.address) as? Expr.Binary ?: return false
                return a.op == BinOp.ADD && resolveInside(a.a) == Expr.Entry(abi.threadLoc, 8) &&
                    (resolveInside(a.b) as? Expr.Const)?.value == 40L
            }
            return isHeapByteArrayConst(x)
        }
        fun isValidScalarCoder(e: Expr, memo: HashMap<SsaValue, Boolean> = HashMap()): Boolean {
            var x = peelCasts(e)
            val bx = x
            if (bx is Expr.Binary && bx.op == BinOp.AND) {
                val ac = (resolveInside(bx.a) as? Expr.Const)?.value
                val bc = (resolveInside(bx.b) as? Expr.Const)?.value
                if (bc == 1L || bc == 0xFFL) x = peelCasts(bx.a)
                else if (ac == 1L || ac == 0xFFL) x = peelCasts(bx.b)
            }
            return when (val cur = x) {
                is Expr.Const -> cur.value == 0L || cur.value == 1L
                is Expr.Load -> cur.width == 1 && extractAddOffset(cur.address, proof.coderOff) != null
                is Expr.Binary -> cur.op == BinOp.OR && isValidScalarCoder(cur.a, memo) && isValidScalarCoder(cur.b, memo)
                is Expr.Select -> isValidScalarCoder(cur.yes, memo) && isValidScalarCoder(cur.no, memo)
                is Expr.Use -> {
                    val v = cur.value
                    if (!v.isPhi) return false
                    memo[v]?.let { return it }
                    memo[v] = true
                    val ins = v.phiInputs?.values?.filter { !(it is Expr.Use && it.value === v) }.orEmpty()
                    val ok = ins.isNotEmpty() && ins.all { isValidScalarCoder(it, memo) }
                    memo[v] = ok
                    ok
                }
                else -> false
            }
        }
        fun validCoderValuePair(cExpr: Expr, vExpr: Expr): Boolean {
            val vStr = extractStringFromValueLoad(vExpr)
            if (vStr != null) {
                val cStr = extractStringFromCoderLoad(cExpr)
                if (cStr != null) {
                    return canonWidths(resolveInside(cStr)) == canonWidths(resolveInside(vStr))
                }
                val cConst = peelCasts(cExpr) as? Expr.Const ?: return false
                return cConst.value == 0L || cConst.value == 1L
            }
            if (isFreshByteArray(vExpr)) {
                return isValidScalarCoder(cExpr)
            }
            return false
        }

        val constCoderIfNoBoundary: Expr? = if (coderBoundary == null) {
            val rawCoder = encodeStmt.site.env[abi.intArg(1)] ?: return null
            val resolvedCoder = SsaBuilder.rewrite(rawCoder) { n ->
                if (n is Expr.Use && n.value in inside) passThrough(n.value) else null
            }
            // If `resolvedCoder` is a pass-through exit PHI whose region inputs all resolve to constant 0/1, unwrap it.
            val unwrapped = run {
                var c = peelCasts(resolvedCoder)
                if (c is Expr.Use && c.value.block == exit && c.value.isPhi) {
                    val regionIns = c.value.phiInputs!!.filterKeys { it in region }.values
                        .map { arm -> if (arm is Expr.Use && arm.value in inside) passThrough(arm.value) ?: arm else arm }
                        .map { peelCasts(it) }
                        .distinct()
                    if (regionIns.size == 1) c = regionIns.single()
                }
                c
            }
            val cc = unwrapped as? Expr.Const ?: return null
            if (cc.value != 0L && cc.value != 1L) return null
            cc
        } else null

        if (valueBoundary in liveRegionExitPhis) {
            val preds = valueBoundary.phiInputs!!.keys
            if (preds.isEmpty()) return null
            if (coderBoundary != null && coderBoundary in liveRegionExitPhis && coderBoundary.phiInputs!!.keys != preds) {
                return null
            }
            for (pred in preds) {
                val vArm = valueBoundary.phiInputs!![pred] ?: return null
                val cArm = when {
                    coderBoundary == null -> constCoderIfNoBoundary!!
                    coderBoundary in liveRegionExitPhis -> coderBoundary.phiInputs!![pred] ?: return null
                    else -> Expr.Use(coderBoundary)
                }
                if (!validCoderValuePair(cArm, vArm)) return null
            }
        } else {
            if (coderBoundary != null && coderBoundary in liveRegionExitPhis) return null
            val cArm = coderBoundary?.let { Expr.Use(it) } ?: constCoderIfNoBoundary!!
            if (!validCoderValuePair(cArm, Expr.Use(valueBoundary))) return null
        }

        val getBytesSig = if (isNoArg) {
            CoreSignature("java.lang.String", "getBytes", emptyList(), "byte[]", isStatic = false, isPublic = true, descriptor = "()[B")
        } else {
            CoreSignature("java.lang.String", "getBytes", listOf("java.nio.charset.Charset"), "byte[]", isStatic = false, isPublic = true, descriptor = "(Ljava/nio/charset/Charset;)[B")
        }
        val absorbedExitPhis = LinkedHashSet<SsaValue>().apply {
            if (valueBoundary in liveRegionExitPhis) add(valueBoundary)
            if (coderBoundary != null && coderBoundary in liveRegionExitPhis) add(coderBoundary)
        }
        val copyChainVals = (allChainVals - boundaryValues).toSet()
        log("$tag: proved scalar-replaced concat -> ${getBytesSig.owner}.${getBytesSig.name}${getBytesSig.descriptor} at 0x${encodeStmt.address.toString(16)} (value=${valueBoundary.name}, coder=${coderBoundary?.name ?: constCoderIfNoBoundary})")
        return ScalarReplacedEncode(
            encodeBlock = encodeBlock,
            encodeStmt = encodeStmt,
            getBytesSig = getBytesSig,
            charsetExpr = charsetExpr,
            absorbedExitPhis = absorbedExitPhis,
            copyChainVals = copyChainVals,
        )
    }

    /** 把零扩展后又截回原宽度的写法去掉(trunc4(zext8(x)) 就是 x)，同一个值的不同写法才能比较 */
    private fun canonWidths(e: Expr): Expr = when (e) {
        is Expr.Trunc -> { val a = canonWidths(e.a); if (a is Expr.Ext && !a.signed && a.a.width == e.width) a.a else e.copy(a = a) }
        is Expr.Ext -> e.copy(a = canonWidths(e.a))
        is Expr.Binary -> e.copy(a = canonWidths(e.a), b = canonWidths(e.b))
        else -> e
    }

    private fun references(e: Expr, values: Set<SsaValue>): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value in values) found = true; null }
        return found
    }

    /** 残留在调用现场、phi 之外的真实使用 */
    private fun usedOutsideReally(g: SsaFunction, v: SsaValue, region: Set<Long>, entry: Long, split: Int): Boolean =
        v in liveOutside(g, region, entry, split).second

    /**
     * 区域外真正用到的值：从区域外有副作用的语句(写入、分支条件、返回、调用的实参)出发，沿赋值的定义与 phi 入边传递。
     * 只被死 phi(如循环头上下一轮先写后读的栈槽)引用的值不算。返回(区域外的活值, 被它们或根用到的全部值)
     */
    private var liveCache: Pair<Any, Pair<Set<SsaValue>, Set<SsaValue>>>? = null
    private fun liveOutside(g: SsaFunction, region: Set<Long>, entry: Long, split: Int): Pair<Set<SsaValue>, Set<SsaValue>> {
        val key = listOf(g, region, entry, split)
        liveCache?.let { if (it.first == key) return it.second }
        val outsideDefs = HashSet<SsaValue>()
        for ((b, blk) in g.blocks) {
            if (b !in region) outsideDefs.addAll(blk.phis)
            val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
            for (st in stmts) if (st is Stmt.Assign) outsideDefs.add(st.value)
        }
        val used = HashSet<SsaValue>(); val work = ArrayDeque<SsaValue>()
        fun mark(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && used.add(n.value) && n.value in outsideDefs) work.add(n.value); null } }
        for ((b, blk) in g.blocks) {
            val stmts = if (b == entry) blk.stmts.take(split) else if (b in region) emptyList() else blk.stmts
            for (st in stmts) when (st) {
                is Stmt.Store -> { mark(st.target); mark(st.value) }
                is Stmt.Branch -> mark(st.cond)
                is Stmt.Return -> st.env.values.forEach(::mark)
                is Stmt.Call -> {
                    val locs = argLocs(st.site) ?: abi.allJavaParamLocs
                    locs.forEach { mark(st.site.env[it]) }; mark(st.site.indirect)
                }
                is Stmt.Intrinsic -> st.args.forEach(::mark)
                else -> {}
            }
        }
        while (work.isNotEmpty()) { val x = work.removeFirst(); mark(x.def); x.phiInputs?.values?.forEach(::mark) }
        val r = outsideDefs.filter { it in used }.toSet() to used
        liveCache = key to r
        return r
    }

    /**
     * 入口块的分界：从块尾往前，语句属于区域的条件——本实例或运行时的调用；定义的值只在区域内使用的赋值；
     * 写入目标是区域内新分配的对象。遇到第一条不满足的就停。返回区域起点下标。
     */
    /** 给定实参引用到的值(沿定义传递)：它们必须留在区域外 */
    private var keep: Set<SsaValue> = emptySet()

    private fun splitPoint(g: SsaFunction, entry: Long, region: Set<Long>, instance: Set<CallSite>): Int? {
        val blk = g.blocks.getValue(entry)
        val later = region - entry
        val laterValues = HashSet<SsaValue>()
        for (b in later) { val x = g.blocks.getValue(b); laterValues.addAll(x.phis); for (st in x.stmts) if (st is Stmt.Assign) laterValues.add(st.value) }
        // 从第一次实例调用起，块内其后的语句都属于 API
        val firstCall = blk.stmts.indexOfFirst { it is Stmt.Call && it.site in instance }
        var k = if (firstCall >= 0) firstCall else blk.stmts.size
        val absorbed = HashSet<SsaValue>()
        while (k > 0) {
            val st = blk.stmts[k - 1]
            val ok = when (st) {
                is Stmt.Branch -> true
                is Stmt.Call -> st.site in instance || runtime(st.site)
                is Stmt.Assign -> {
                    val v = st.value
                    v !in keep && (v.def is Expr.CallResult || v.def is Expr.Unknown || onlyUsedIn(g, v, region, entry, k - 1))
                }
                is Stmt.Store -> charStores?.contains(st) == true
                else -> false
            }
            if (!ok) break
            if (st is Stmt.Assign) absorbed.add(st.value)
            k--
        }
        // 区域里的调用必须都在分界之后
        if (blk.stmts.take(k).any { it is Stmt.Call && it.site in instance }) return null
        return k
    }

    private fun onlyUsedIn(g: SsaFunction, v: SsaValue, region: Set<Long>, entry: Long, index: Int): Boolean {
        var outside = false
        fun scan(e: Expr?) { if (e != null && !outside) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value === v) outside = true; null } }
        for ((b, blk) in g.blocks) {
            if (b in region && b != entry) continue
            val stmts = if (b == entry) blk.stmts.take(index) else blk.stmts
            for (p in blk.phis) p.phiInputs!!.forEach { (from, e) -> if (from !in region) scan(e) }
            for (st in stmts) when (st) {
                is Stmt.Assign -> scan(st.value.def)
                is Stmt.Store -> { scan(st.target); scan(st.value) }
                is Stmt.Branch -> scan(st.cond)
                is Stmt.Return -> st.env.values.forEach(::scan)
                is Stmt.Call -> {}   // 调用现场的寄存器快照不算使用
                else -> {}
            }
        }
        return !outside
    }

    /** 区域内的调用只有本实例与运行时；异常边与出口都在区域内或出口块；没有用户级写入以外的东西无法核实 */
    private fun valid(g: SsaFunction, inner: Set<Long>, instance: Set<CallSite>, exits: Set<Long>, tag: String, quiet: Boolean, forbidIndirect: Boolean = false): Boolean {
        for (b in inner) {
            val blk = g.blocks.getValue(b)
            if (blk.stmts.any { it is Stmt.Return }) {
                if (!quiet) log("$tag: return inside region at 0x${b.toString(16)}"); return false
            }
            // 没有帧记录的调用(虚调用等)夹在实例内部：concat 区域绝不允许吞掉外部虚调用
            for (st in blk.stmts) if (st is Stmt.Call && st.site !in instance &&
                    (if (charStores != null) st.site.target?.let { binary.svmMapping().getMethodName(it) }
                        != "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters"
                     else !runtime(st.site) && (stackOf(st.site) != null || (forbidIndirect && st.site.indirect != null)))) {
                if (!quiet) log("$tag: foreign call at 0x${st.address.toString(16)}"); return false
            }
            // 写入只能是 API 自己的：线程内存、区域里新分配的对象(或本实例调用返回的对象)。用户代码的写入被排进区域的，整体换掉会丢
            for (st in blk.stmts) if (st is Stmt.Store && !ownStore(st, instance)) {
                if (!quiet) log("$tag: foreign store at 0x${st.address.toString(16)} [${st.target}]"); return false
            }
            for (s in blk.succ) if (s !in exits && s !in inner && g.blocks.containsKey(s)) {
                // 离开区域只能去出口
                if (!quiet) log("$tag: edge 0x${b.toString(16)} → 0x${s.toString(16)} leaves the region"); return false
            }
        }
        return true
    }

    private fun ownStore(st: Stmt.Store, instance: Set<CallSite>): Boolean {
        var threadMemory = false
        SsaBuilder.rewrite(st.target) { n -> if (n is Expr.Entry && n.loc == abi.threadLoc) threadMemory = true; null }
        if (threadMemory) return true
        charStores?.let { return st in it }
        // phi 的各入边展开到头后是同一个值(如一边从寄存器、一边从栈槽重新取出的同一个对象)：就是那个值
        fun root(e: Expr, seen: HashSet<SsaValue> = HashSet()): Expr {
            var x = e; var n = 0
            while (x is Expr.Use && n++ < 64) {
                val v = x.value
                x = v.def ?: run {
                    if (!seen.add(v)) return x
                    val r = v.phiInputs?.values?.filter { !(it is Expr.Use && it.value === v) }?.map { root(it, seen) }?.filter { !(it is Expr.Use && it.value === v) }?.distinct()?.singleOrNull()
                    seen.remove(v)
                    r ?: return x
                }
            }
            return x
        }
        // 地址的加法各项(基址 + 常量偏移 + 变址)里恰有一项是区域里分配的对象
        val terms = ArrayList<Expr>()
        fun flatten(e: Expr) { val x = root(e); if (x is Expr.Binary && x.op == BinOp.ADD) { flatten(x.a); flatten(x.b) } else terms.add(x) }
        flatten(st.target)
        // 新对象：分配桩的结果、本实例调用的结果，或线程本地分配缓冲区的顶指针(r15+40，快路径上就地切出的新对象)；
        // 快慢两条分配路径在 phi 汇合时，各入边都是新对象
        fun fresh(t: Expr, seen: HashSet<SsaValue> = HashSet()): Boolean {
            var y = t; var n = 0
            while (y is Expr.Use && y.value.def != null && n++ < 64) y = y.value.def!!
            val z = y
            if (z is Expr.Use) return z.value.isPhi && seen.add(z.value) && z.value.phiInputs!!.values.all { fresh(it, seen) }
            if (z is Expr.CallResult) return z.loc == abi.intRetLoc && (z.call in instance || allocatedType(z.call) != null)
            if (z is Expr.Load && z.width == 8) { val a = z.address; return a is Expr.Binary && a.op == BinOp.ADD && a.a == Expr.Entry(abi.threadLoc, 8) && a.b == Expr.Const(40, 8) }
            return false
        }
        val objects = terms.filter { t -> fresh(t) }
        if (debug && objects.size != 1) log("ownStore 0x${st.address.toString(16)} terms=$terms phis=${terms.filterIsInstance<Expr.Use>().map { it.value.toString() + " / " + it.value.phiInputs?.values?.map { i -> root(i) } }}")
        return objects.size == 1
    }

    // ---------------------------------------------------------------- 签名与实参

    private fun apiSignature(key: Key, sites: List<CallSite>): CoreSignature? {
        val lines = sites.mapNotNull { s -> stackOf(s)?.let { st -> st[st.size - 2].sourceLineNumber.takeIf { it > 0 } } }.toSet()
        val shapes = Signatures.shapes(binary, key.owner, key.name).filter { it.isPublic }
        val shape = shapes.singleOrNull() ?: shapes.filter { sh -> lines.isNotEmpty() && lines.all { it in sh.lines } }.singleOrNull() ?: return null
        return Signatures.fromDescriptor(key.owner, key.name, shape.descriptor, shape.isStatic, true)
    }

    /**
     * 实参：区域外定义、区域内用到的非常量值，与 API 参数一一对应(目前只处理至多一个非常量参数)；
     * 接收者取区域内类型恰为 API 所属类的唯一镜像堆常量。
     */
    private fun arguments(g: SsaFunction, sig: CoreSignature, region: Set<Long>, entry: Long, split: Int, inside: Set<SsaValue>, tag: String): List<Expr>? {
        val free = LinkedHashSet<SsaValue>()
        val heap = LinkedHashSet<Long>()
        fun scan(e: Expr?) {
            if (e == null) return
            SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Use && n.value !in inside) {
                    val c = constantOffset(n)
                    if (c != null) heap.add(c) else free.add(n.value)
                }
                if (n is Expr.Binary) constantOffset(n)?.let { heap.add(it) }
                // 静态字段的读取：load4[r14 + C] 读出的压缩引用在镜像堆里指向的对象
                if (n is Expr.Load && n.width == 4) staticReference(n.address)?.let { heap.add(it) }
                null
            }
        }
        for (b in region) {
            val blk = g.blocks.getValue(b)
            val stmts = if (b == entry) blk.stmts.drop(split) else blk.stmts
            if (b != entry) for (p in blk.phis) p.phiInputs!!.forEach { (from, e) -> if (from in region || from == entry) scan(e) }
            for (st in stmts) when (st) {
                is Stmt.Assign -> scan(st.value.def)
                is Stmt.Store -> { scan(st.target); scan(st.value) }
                is Stmt.Branch -> scan(st.cond)
                is Stmt.Call -> st.site.env.values.forEach(::scan)
                else -> {}
            }
        }
        // 寄存器快照里带进来的无关值：只保留在区域内被运算真正用到的
        val used = free.filter { v -> region.any { b -> val blk = g.blocks.getValue(b); val stmts = if (b == entry) blk.stmts.drop(split) else blk.stmts
            stmts.any { st -> when (st) { is Stmt.Assign -> st.value.def?.let { d -> refs(d, v) } == true; is Stmt.Store -> refs(st.target, v) || refs(st.value, v); is Stmt.Branch -> refs(st.cond, v); else -> false } } } }
            .filter { v -> v.def !is Expr.Unknown && v.loc != Loc.Flags }
        val params = sig.params
        if (params.size > 1) { log("$tag: ${params.size} parameters not handled yet"); return null }
        val out = ArrayList<Expr>()
        var rest = used
        if (debug) log("$tag: heap=${heap.map { "0x" + it.toString(16) + ":" + (binary.getInstanceFromHeap(it)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo)?.className }} fields=${fieldAddresses(g, region, entry, split).map { "0x" + it.toString(16) }.take(20)} used=${used.map { it.name + "=" + it.def }}")
        if (!sig.isStatic) {
            // 堆常量对象本身，或字段地址(对象起点 + 字段偏移)所在的对象
            val receivers = (heap + fieldAddresses(g, region, entry, split).mapNotNull { k -> containingObject(k, sig.owner) })
                .filter { off -> (binary.getInstanceFromHeap(off)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo)?.className == sig.owner }
                .distinct()
            val r = receivers.singleOrNull()
            if (r != null) out.add(Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8), Expr.Const(r, 8), 8))
            else {
                // 接收者不是堆常量(如从静态字段读出)：外来输入里被当作指针解引用的那一个
                val pointers = used.filter { v -> dereferenced(g, v, region, entry, split) }
                val p = pointers.singleOrNull() ?: run { log("$tag: receiver candidates heap=${receivers.size} pointers=${pointers.map { it.name }}"); return null }
                out.add(Expr.Use(p)); rest = used - p
            }
        }
        when (params.size) {
            0 -> if (rest.isNotEmpty()) { log("$tag: unexpected inputs ${rest.map { it.name }}"); return null }
            1 -> out.add(Expr.Use(rest.singleOrNull() ?: run { log("$tag: inputs ${rest.map { it.name }} for one parameter"); return null }))
        }
        return out
    }

    /** v 在区域内作为内存访问的基址 */
    private fun dereferenced(g: SsaFunction, v: SsaValue, region: Set<Long>, entry: Long, split: Int): Boolean {
        var found = false
        fun scan(e: Expr) { SsaBuilder.rewrite(e) { n -> if (n is Expr.Load && refs(n.address, v)) found = true; null } }
        for (b in region) {
            val blk = g.blocks.getValue(b)
            for (st in if (b == entry) blk.stmts.drop(split) else blk.stmts) when (st) {
                is Stmt.Assign -> st.value.def?.let(::scan)
                is Stmt.Store -> { if (refs(st.target, v)) found = true; scan(st.value) }
                is Stmt.Branch -> scan(st.cond)
                else -> {}
            }
        }
        return found
    }

    private fun refs(e: Expr, v: SsaValue): Boolean { var f = false; SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value === v) f = true; null }; return f }

    /** 区域内访存用到的常量地址 r14 + K */
    private fun fieldAddresses(g: SsaFunction, region: Set<Long>, entry: Long, split: Int): Set<Long> {
        val out = HashSet<Long>()
        fun addr(a: Expr) {
            var x = a; var n = 0
            while (x is Expr.Use && x.value.def != null && n++ < 32) x = x.value.def!!
            if (x is Expr.Binary && x.op == BinOp.ADD && (x.a as? Expr.Entry)?.loc == abi.heapBaseLoc && x.b is Expr.Const) out.add((x.b as Expr.Const).value)
        }
        for (b in region) {
            val blk = g.blocks.getValue(b)
            for (st in if (b == entry) blk.stmts.drop(split) else blk.stmts) {
                val es = when (st) { is Stmt.Assign -> listOfNotNull(st.value.def); is Stmt.Store -> { addr(st.target); listOf(st.value) }; is Stmt.Branch -> listOf(st.cond); else -> emptyList() }
                for (e in es) SsaBuilder.rewrite(e) { n -> if (n is Expr.Load) addr(n.address); null }
            }
        }
        return out
    }

    /** 往回按 8 字节找起点为 owner 类对象、且覆盖 k 的对象(对象不超过 512 字节) */
    private fun containingObject(k: Long, owner: String): Long? {
        for (d in 0L..512L step 8) {
            val start = k - d
            if (start <= 0) return null
            val info = binary.getInstanceFromHeap(start)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo ?: continue
            return if (info.className == owner) start else null
        }
        return null
    }

    private fun staticReference(address: Expr): Long? {
        var x = address; var n = 0
        while (x is Expr.Use && x.value.def != null && n++ < 32) x = x.value.def!!
        if (x !is Expr.Binary || x.op != BinOp.ADD) return null
        val a = x.a; val b = x.b
        if (!(a is Expr.Entry && a.loc == abi.heapBaseLoc && b is Expr.Const)) return null
        return try {
            val target = (binary.readIntFromHeap(b.value).toLong() and 0xffffffffL) * 8
            if (target > 0 && binary.getInstanceFromHeap(target)?.value != null) target else null
        } catch (t: Throwable) { null }
    }

    /** r14 + C(可经复制)：镜像堆常量的偏移 */
    private fun constantOffset(e: Expr): Long? {
        var x = e; var n = 0
        while (x is Expr.Use && x.value.def != null && n++ < 32) x = x.value.def!!
        if (x !is Expr.Binary || x.op != BinOp.ADD) return null
        val a = x.a; val b = x.b
        return if (a is Expr.Entry && a.loc == abi.heapBaseLoc && b is Expr.Const && binary.getInstanceFromHeap(b.value)?.value != null) b.value else null
    }

    private class StringGetBytesProof(
        val valueOff: Long,
        val coderOff: Long,
        val charsetVerified: Boolean,
        val charsetLines: Set<Int>,
        val noArgVerified: Boolean,
        val noArgLines: Set<Int>,
    )

    companion object {
        private val stringGetBytesProofCache = java.util.WeakHashMap<BinaryFile, StringGetBytesProof?>()

        private fun stringGetBytesProof(binary: BinaryFile): StringGetBytesProof? = synchronized(stringGetBytesProofCache) {
            if (stringGetBytesProofCache.containsKey(binary)) return@synchronized stringGetBytesProofCache[binary]
            val built = proveStringGetBytes(binary)
            stringGetBytesProofCache[binary] = built
            built
        }

        private fun proveStringGetBytes(binary: BinaryFile): StringGetBytesProof? {
            val home = PlatformJdk.homeFor(binary) ?: return null
            val methods = io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk("java.lang.String", home) ?: return null
            val encodeMethods = methods.filter { it.name == "encode" }
            if (encodeMethods.size != 1) return null
            val encodeMethod = encodeMethods.single()
            if (encodeMethod.descriptor != "(Ljava/nio/charset/Charset;B[B)[B" || (encodeMethod.access and 0x0008) == 0) return null

            val coderMethod = methods.singleOrNull {
                it.name == "coder" && it.descriptor == "()B" && (it.access and 0x0008) == 0 && !it.hasExceptionHandlers
            } ?: return null
            val coderOk = coderMethod.instructions.any {
                it.opcode == 180 && it.member?.let { m ->
                    m.owner == "java.lang.String" && m.name == "coder" && m.descriptor == "B"
                } == true
            } && coderMethod.instructions.none {
                it.opcode in setOf(179, 181, 182, 183, 184, 185, 186)
            }
            if (!coderOk) return null

            fun isAload(ins: io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction, slot: Int): Boolean =
                (slot in 0..3 && ins.opcode == 42 + slot) || (ins.opcode == 25 && ins.local == slot)

            fun matchesEncodeTail(insns: List<io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction>, start: Int): Boolean {
                if (start < 0 || start + 5 != insns.size) return false
                val i0 = insns[start]
                val i1 = insns[start + 1]
                val i2 = insns[start + 2]
                val i3 = insns[start + 3]
                val i4 = insns[start + 4]
                return isAload(i0, 0) &&
                    i1.opcode == 182 && i1.member?.let { it.owner == "java.lang.String" && it.name == "coder" && it.descriptor == "()B" } == true &&
                    isAload(i2, 0) &&
                    i3.opcode == 180 && i3.member?.let { it.owner == "java.lang.String" && it.name == "value" && it.descriptor == "[B" } == true &&
                    i4.opcode == 184 && i4.member?.let { it.owner == "java.lang.String" && it.name == "encode" && it.descriptor == "(Ljava/nio/charset/Charset;B[B)[B" } == true
            }

            val gbCs = methods.singleOrNull {
                it.name == "getBytes" && it.descriptor == "(Ljava/nio/charset/Charset;)[B" &&
                    (it.access and 0x0001) != 0 && (it.access and 0x0008) == 0 && !it.hasExceptionHandlers
            }
            val gbCsOk = gbCs != null && run {
                val ins = gbCs.instructions
                ins.size >= 7 &&
                    ins.last().opcode == 176 &&
                    isAload(ins[ins.size - 7], 1) &&
                    matchesEncodeTail(ins.dropLast(1), ins.size - 6) &&
                    ins.take(ins.size - 7).none {
                        it.opcode in setOf(179, 181, 182, 185, 186) ||
                            (it.opcode == 183 && it.member?.owner != "java.lang.NullPointerException") ||
                            (it.opcode == 184 && it.member?.let { m -> m.owner == "java.util.Objects" && m.name == "requireNonNull" } != true)
                    }
            }

            val gbNoArg = methods.singleOrNull {
                it.name == "getBytes" && it.descriptor == "()[B" &&
                    (it.access and 0x0001) != 0 && (it.access and 0x0008) == 0 && !it.hasExceptionHandlers
            }
            val gbNoArgOk = gbNoArg != null && run {
                val ins = gbNoArg.instructions
                ins.size == 7 &&
                    ins[0].opcode == 184 && ins[0].member?.let {
                        it.owner == "java.nio.charset.Charset" && it.name == "defaultCharset" && it.descriptor == "()Ljava/nio/charset/Charset;"
                    } == true &&
                    matchesEncodeTail(ins.dropLast(1), 1) &&
                    ins.last().opcode == 176
            }
            if (!gbCsOk && !gbNoArgOk) return null

            val hubs = Hubs.of(binary)
            val strHub = hubs.hub("java.lang.String") ?: return null
            val byteArrHub = hubs.hub("byte[]") ?: hubs.hub("[B") ?: return null
            val sampleRaw = try {
                binary.readIntFromHeap(strHub.offset + binary.getHubNamePtrOffset())
            } catch (_: Throwable) { 0 }
            val sampleOff = (sampleRaw.toLong() and 0xFFFF_FFFFL) shl 3
            if (sampleOff <= 0L) return null
            val sampleInfo = try {
                binary.getInstanceFromHeap(sampleOff)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
            } catch (_: Throwable) { null } ?: return null
            val sampleBytes = try { binary.readHeapBytes(sampleOff, 16) } catch (_: Throwable) { return null }
            fun leInt(buf: ByteArray, pos: Int): Long =
                (buf[pos].toLong() and 0xFFL) or
                    ((buf[pos + 1].toLong() and 0xFFL) shl 8) or
                    ((buf[pos + 2].toLong() and 0xFFL) shl 16) or
                    ((buf[pos + 3].toLong() and 0xFFL) shl 24)
            val valueOff = 4L
            val coderOff = 12L
            val sampleArrOff = leInt(sampleBytes, valueOff.toInt()) shl 3
            val sampleCoder = sampleBytes[coderOff.toInt()].toInt() and 0xFF
            if (sampleArrOff <= 0L || sampleCoder !in 0..1) return null
            val sampleArrHdr = try { binary.readHeapBytes(sampleArrOff, 8) } catch (_: Throwable) { return null }
            if (((leInt(sampleArrHdr, 0) ushr 5) shl 3) != byteArrHub.offset) return null
            val sampleArrLen = leInt(sampleArrHdr, 4).toInt()
            val layoutOk = (sampleCoder == 0 && sampleArrLen == sampleInfo.value.length) ||
                (sampleCoder == 1 && sampleArrLen == sampleInfo.value.length * 2)
            if (!layoutOk) return null

            return StringGetBytesProof(
                valueOff = valueOff,
                coderOff = coderOff,
                charsetVerified = gbCsOk,
                charsetLines = if (gbCsOk) gbCs!!.sourceLines else emptySet(),
                noArgVerified = gbNoArgOk,
                noArgLines = if (gbNoArgOk) gbNoArg!!.sourceLines else emptySet(),
            )
        }
    }
}
