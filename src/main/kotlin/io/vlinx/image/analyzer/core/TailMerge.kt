package io.vlinx.image.analyzer.core

import io.vlinx.logging.Logger

/**
 * 尾部复制的逆操作。
 *
 * 编译器有时把一段代码之后的部分整段复制到各条路径上(例如拼接里 s1 为空时直接 new String(s2) 的快路径，
 * 后面的 println、循环里的 n -= k 等语句各复制了一份)，于是这段代码的几条路径迟迟不汇合。
 * 两段尾部结构相同时——有副作用的语句一一对应、调用同一目标、用到的值按定义递归比较相同、分支两边分别对应——
 * 把通向第二段的边改到第一段，第二段随之不可达。两段各自用到的、在尾部之外定义的不同值，在第一段起点
 * 用 phi 汇合。比较只依赖二进制里的事实(指令语义)，认不出就不动。
 *
 * 比较时不计 API 自己的副作用：写入它新分配的对象(构造)、写线程内存(安全点计数、TLAB 顶端)。
 * 这类写入不会与用户代码的读取相互影响(新对象此前没人引用，线程内存不是 Java 可见的状态)。
 */
internal class TailMerge(
    private val runtime: (CallSite) -> Boolean,
    /** 调用的实参位置；null 表示不知道，比较全部参数寄存器 */
    private val argLocs: (CallSite) -> List<Loc>?,
    /** 分配桩调用分配的类型；不是分配桩时为 null */
    private val allocatedType: (CallSite) -> String?,
    /** Outside a proved API region, every store is observable to the proof. */
    private val compareAllStores: Boolean = false,
    private val abi: TargetAbi = TargetAbi.current(),
) {
    private val debug = System.getenv("NIA_API_DEBUG") == "1" || System.getenv("NIA_PROXY_DEBUG") == "1"
    private fun log(s: String) { if (debug) Logger.INFO("tail-merge $s") }

    private class Fail(msg: String) : Exception(msg)

    /**
     * 一次 API 调用的各条路径各自产生结果(拼接的 newString、快路径的 new String(s2)、整段内联时区域里填好的新字符串)，
     * 之后的代码可能被整段复制，各路径在很远处(甚至循环头)才汇合。续接点有两种找法：
     *  - 产生结果的调用(结果不再被本实例其他调用用到)之后；
     *  - 从各调用的最近公共后支配块的前驱往回走，到这条路径上最后一条属于 API 的语句之后。
     * 续接点不止一个时，两两证明尾部等价后合并到一处。返回新的函数；什么都没做时返回 null。
     */
    fun mergeTails(g0: SsaFunction, sites: Set<CallSite>, homes: Set<Long>, operands: List<Expr>): SsaFunction? {
        this.sites = sites; this.operands = operands
        var g = g0
        var changed = false
        repeat(6) {
            val lists = ArrayList<List<Long>>()
            producerConts(g, sites).let { (h, c) -> if (h !== g) { g = h; changed = true }; lists.add(c) }
            idomExitConts(g, sites, homes).let { (h, c) -> if (h !== g) { g = h; changed = true }; lists.add(c) }
            exitConts(g, sites, homes).let { (h, c) -> if (h !== g) { g = h; changed = true }; lists.add(c) }
            var merged: SsaFunction? = null
            loop@ for (list in lists) {
                if (list.size < 2) continue
                for (i in list.indices) for (j in list.indices) {
                    if (i == j) continue
                    merged = try { merge(g, list[i], list[j]) } catch (f: Fail) { log("0x${list[i].toString(16)} / 0x${list[j].toString(16)}: ${f.message}"); null }
                    if (merged != null) { log("merged 0x${list[j].toString(16)} into 0x${list[i].toString(16)}"); break@loop }
                }
            }
            g = merged ?: return if (changed) g else null
            changed = true
        }
        return if (changed) g else null
    }

    /** Prove structural equivalence of duplicated continuations `a` and `b` and merge `b` into `a`, or return null. */
    fun mergePair(g: SsaFunction, a: Long, b: Long): SsaFunction? {
        this.sites = emptySet()
        this.operands = emptyList()
        return try {
            merge(g, a, b)
        } catch (f: Fail) {
            log("pair 0x${a.toString(16)} / 0x${b.toString(16)}: ${f.message}")
            null
        }
    }

    /** 产生结果的调用之后的续接点 */
    private fun producerConts(g0: SsaFunction, sites: Set<CallSite>): Pair<SsaFunction, List<Long>> {
        var g = g0
        // 被本实例调用用到的调用结果
        val consumed = HashSet<CallSite>()
        for (blk in g.blocks.values) for (st in blk.stmts) if (st is Stmt.Call && st.site in sites) {
            for (e in st.site.env.values + listOfNotNull(st.site.indirect)) SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Use) (rootDef(n) as? Expr.CallResult)?.let { consumed.add(it.call) }
                if (n is Expr.CallResult) consumed.add(n.call)
                null
            }
        }
        val conts = LinkedHashSet<Long>()
        for (home in g.blocks.keys.toList()) {
            val blk = g.blocks.getValue(home)
            val i = blk.stmts.indexOfLast { it is Stmt.Call && it.site in sites }
            if (i < 0) continue
            if ((blk.stmts[i] as Stmt.Call).site in consumed) continue
            val cut = splitAfter(g, home, i)
            if (cut != null) { g = cut.first; conts.add(cut.second) }
            else g.blocks.getValue(home).succ.singleOrNull()?.let(conts::add)
        }
        return g to conts.toList()
    }

    /** 从公共后支配块的各前驱往回走，到这条路径上最后一条属于 API 的语句之后 */
    private fun exitConts(g0: SsaFunction, sites: Set<CallSite>, homes: Set<Long>): Pair<SsaFunction, List<Long>> {
        var g = g0
        val pdom = postDominators(g)
        val returning = homes.filter { pdom[it] != null }
        if (returning.isEmpty()) return g to emptyList()
        val exit = returning.map { pdom.getValue(it) }.reduce { a, b -> a intersect b }.filter { it !in homes }
            .maxByOrNull { pdom[it]?.size ?: 0 }
        val entry = commonDominator(g, homes) ?: return g to emptyList()
        // 没有公共后支配块：各路径各自返回(返回语句也被复制了)，从各个返回块往回走
        val ends = if (exit != null) g.blocks.getValue(exit).pred.toList()
            else g.blocks.values.filter { b -> b.stmts.any { it is Stmt.Return } && dominates(g, entry, b.start) }.map { it.start }
        fun isApiRuntime(site: CallSite): Boolean {
            if (!runtime(site)) return false
            val alloc = allocatedType(site)
            return alloc == null || alloc == "byte[]" || alloc == "java.lang.String"
        }
        fun isApiAllocStore(st: Stmt.Store): Boolean {
            var base = rootDef(st.target)
            if (base is Expr.Binary && base.op == BinOp.ADD && rootDef(base.b) is Expr.Const) base = rootDef(base.a)
            val r = base as? Expr.CallResult ?: return false
            return TargetAbi.isIntReturn(r.loc) && isApiRuntime(r.call)
        }
        fun owned(st: Stmt) = st is Stmt.Call && (st.site in sites || isApiRuntime(st.site)) || st is Stmt.Store && isApiAllocStore(st)
        val conts = LinkedHashSet<Long>()
        for (p in ends) {
            if (!dominates(g, entry, p)) continue
            var x = p; var after: Long? = null; var steps = 0
            while (steps++ < 64) {
                val blk = g.blocks.getValue(x)
                val k = blk.stmts.indexOfLast(::owned)
                if (k >= 0) {
                    val cut = splitAfter(g, x, k)
                    if (cut != null) { g = cut.first; conts.add(cut.second) } else after?.let(conts::add)
                    break
                }
                val up = blk.pred.singleOrNull()
                if (up == null || g.blocks.getValue(up).succ.size != 1 || !dominates(g, entry, up) || up == entry) { conts.add(x); break }
                after = x; x = up
            }
        }
        exit?.let(conts::remove)
        return g to conts.toList()
    }

    /**
     * Walks backwards along `idom` from each duplicated tail end (past TLAB/card-barrier diamonds inside
     * duplicated user code such as `new IllegalStateException(msg)`) to the continuation right after the
     * last API-owned statement on that path, so `merge` can prove structural equivalence and hoist the tail.
     */
    private fun idomExitConts(g0: SsaFunction, sites: Set<CallSite>, homes: Set<Long>): Pair<SsaFunction, List<Long>> {
        var g = g0
        val pdom = postDominators(g)
        val returning = homes.filter { pdom[it] != null }
        if (returning.isEmpty()) return g to emptyList()
        val exit = returning.map { pdom.getValue(it) }.reduce { a, b -> a intersect b }.filter { it !in homes }
            .maxByOrNull { pdom[it]?.size ?: 0 }
        val entry = commonDominator(g, homes) ?: return g to emptyList()
        val ends = if (exit != null) g.blocks.getValue(exit).pred.toList()
            else g.blocks.values.filter { b -> b.stmts.any { it is Stmt.Return } && dominates(g, entry, b.start) }.map { it.start }
        fun isApiRuntime(site: CallSite): Boolean {
            if (!runtime(site)) return false
            val alloc = allocatedType(site)
            return alloc == null || alloc == "byte[]" || alloc == "java.lang.String"
        }
        fun isApiAllocStore(st: Stmt.Store): Boolean {
            var base = rootDef(st.target)
            if (base is Expr.Binary && base.op == BinOp.ADD && rootDef(base.b) is Expr.Const) base = rootDef(base.a)
            val r = base as? Expr.CallResult ?: return false
            return TargetAbi.isIntReturn(r.loc) && isApiRuntime(r.call)
        }
        fun owned(st: Stmt) = st is Stmt.Call && (st.site in sites || isApiRuntime(st.site)) || st is Stmt.Store && isApiAllocStore(st)
        val conts = LinkedHashSet<Long>()
        for (p in ends) {
            if (!dominates(g, entry, p)) continue
            var x = p; var after: Long? = null; var steps = 0
            while (steps++ < 64) {
                val blk = g.blocks[x] ?: break
                val k = blk.stmts.indexOfLast(::owned)
                if (k >= 0) {
                    val cut = splitAfter(g, x, k)
                    if (cut != null) { g = cut.first; conts.add(cut.second) } else after?.let(conts::add)
                    break
                }
                val up = blk.idom
                if (up == null || up == x || !dominates(g, entry, up) || up == entry) { conts.add(x); break }
                after = x; x = up
            }
        }
        exit?.let(conts::remove)
        return g to conts.toList()
    }

    /**
     * API 内部的分支(条件只来自本实例调用的返回值与常量，如 newString 判断结果是 LATIN1 还是 UTF16)：
     * 两边都建出同一个结果、随后执行同一段 Java 代码(编译器按两边各复制了一份并各自优化，结构对不上)。
     * 固定走一边——不走只通向抛出的那边，否则走顺序落下的那边——另一边连同复制出的代码一起去掉。
     * 返回新的函数；没有这样的分支时返回 null。
     */
    fun pruneInternalBranches(g0: SsaFunction, sites: Set<CallSite>, homes: Set<Long>): SsaFunction? {
        var g = g0
        val entry = commonDominator(g, homes) ?: return null
        fun internal(e: Expr, seen: HashSet<SsaValue>): Boolean {
            var ok = true
            SsaBuilder.rewrite(e) { n ->
                when {
                    !ok -> {}
                    n is Expr.CallResult -> if (n.call !in sites) ok = false
                    n is Expr.Entry -> ok = false
                    n is Expr.Load -> ok = false
                    n is Expr.Unknown -> ok = false
                    n is Expr.Use -> if (seen.add(n.value)) {
                        val v = n.value
                        ok = if (v.isPhi) v.phiInputs!!.values.all { internal(it, seen) } else v.def?.let { internal(it, seen) } ?: false
                    }
                    else -> {}
                }
                if (n is Expr.Use) n else null
            }
            return ok
        }
        fun terminates(start: Long): Boolean {
            var at = start; var steps = 0
            while (steps++ < 8) {
                val blk = g.blocks[at] ?: return false
                if (blk.stmts.any { it is Stmt.Terminate }) return true
                if (blk.stmts.any { it is Stmt.Branch || it is Stmt.Return }) return false
                at = blk.succ.singleOrNull() ?: return false
            }
            return false
        }
        var changed = false
        repeat(16) {
            val cand = g.blocks.entries.firstOrNull { (b, blk) ->
                val br = blk.stmts.lastOrNull() as? Stmt.Branch ?: return@firstOrNull false
                blk.succ.size == 2 && dominates(g, entry, b) && internal(br.cond, HashSet()) &&
                    // 条件里至少有一个本实例调用的结果(纯常量条件由常量折叠处理)
                    run { var hit = false; fun look(e: Expr, seen: HashSet<SsaValue>) { SsaBuilder.rewrite(e) { n -> if (n is Expr.CallResult) hit = true; if (n is Expr.Use && seen.add(n.value)) { n.value.def?.let { look(it, seen) }; n.value.phiInputs?.values?.forEach { look(it, seen) } }; if (n is Expr.Use) n else null } }; look(br.cond, HashSet()); hit }
            } ?: return if (changed) g else null
            val b = cand.key; val br = cand.value.stmts.last() as Stmt.Branch
            val keep = when {
                terminates(br.fallthrough) && !terminates(br.taken) -> br.taken
                else -> br.fallthrough
            }
            val drop = if (keep == br.taken) br.fallthrough else br.taken
            log("prune internal branch at 0x${br.address.toString(16)} keep 0x${keep.toString(16)}")
            g = dropEdge(g, b, drop)
            changed = true
        }
        return if (changed) g else null
    }

    /** 去掉 b → drop 这条边(b 末尾的分支换成直接走另一边)，删去由此不可达的块 */
    private fun dropEdge(g: SsaFunction, b: Long, drop: Long): SsaFunction {
        val blk = g.blocks.getValue(b)
        if (blk.stmts.lastOrNull() is Stmt.Branch) blk.stmts.removeAt(blk.stmts.size - 1)
        blk.succ.remove(drop)
        g.blocks[drop]?.let { d -> d.pred.remove(b); for (p in d.phis) p.phiInputs!!.remove(b) }
        val reach = HashSet<Long>(); val todo = ArrayDeque(listOf(g.entry))
        while (todo.isNotEmpty()) { val x = todo.removeFirst(); if (x in g.blocks && reach.add(x)) todo.addAll(g.blocks.getValue(x).succ) }
        val blocks = LinkedHashMap<Long, SsaBlock>()
        for ((k, v) in g.blocks) if (k in reach) blocks[k] = v
        for (x in blocks.values) {
            x.pred.retainAll(reach)
            for (p in x.phis) p.phiInputs!!.keys.retainAll(x.pred)
        }
        computeDominators(g.entry, blocks)
        return SsaFunction(g.entry, blocks, g.values, g.unsupported, g.abi)
    }

    /** 沿拷贝与单一入边的 phi 回溯到定义 */
    private fun rootDef(e: Expr): Expr {
        var x = e; var n = 0
        while (x is Expr.Use && n++ < 64) {
            val v = x.value
            x = v.def ?: v.phiInputs?.values?.filter { !(it is Expr.Use && it.value === v) }?.distinct()?.singleOrNull() ?: return x
        }
        return x
    }

    /** API 自己的写入：线程内存、它新分配的对象 */
    private fun ignorable(st: Stmt.Store): Boolean {
        if (compareAllStores) return false
        var threadMemory = false
        SsaBuilder.rewrite(st.target) { n -> if (n is Expr.Entry && TargetAbi.isThread(n.loc)) threadMemory = true; null }
        if (threadMemory) return true
        var base = rootDef(st.target)
        if (base is Expr.Binary && base.op == BinOp.ADD && rootDef(base.b) is Expr.Const) base = rootDef(base.a)
        val r = base as? Expr.CallResult ?: return false
        return TargetAbi.isIntReturn(r.loc) && allocatedType(r.call) != null
    }

    // ---------------------------------------------------------------- 等价比较

    /** 沿纯拷贝回溯到原值。高 32 位已知为 0 的值经 32 位搬运(mov r32, r32)仍是它本身；单一入边的 phi 就是那个入边 */
    private fun canon(e: Expr): Expr {
        var x = e; var n = 0
        while (n++ < 64) {
            if (x is Expr.Use && x.value.isPhi) {
                val v = x.value
                x = v.phiInputs!!.values.filter { !(it is Expr.Use && it.value === v) }.distinct().singleOrNull() ?: break
                continue
            }
            val d = if (x is Expr.Use) x.value.def ?: break else x
            val inner = (d as? Expr.Ext)?.takeIf { !it.signed && it.width == 8 }?.let { (it.a as? Expr.Trunc)?.takeIf { t -> t.width == 4 }?.a }
            x = when {
                x is Expr.Use && d is Expr.Use -> d
                inner != null && upperZero(inner, 0) -> inner
                else -> break
            }
        }
        return x
    }

    private fun upperZero(e: Expr, depth: Int): Boolean = depth < 16 && when (e) {
        is Expr.Ext -> !e.signed && e.width == 8 && e.a.width <= 4
        is Expr.Const -> e.width == 8 && e.value in 0L..0xffffffffL
        is Expr.Use -> e.value.def?.let { upperZero(it, depth + 1) } ?: false
        else -> false
    }

    /** 本次合并针对的 API 实例调用 */
    private var sites: Set<CallSite> = emptySet()
    /** 本实例的操作数：实例调用换掉后，它们是那些调用对区域外值的全部使用 */
    private var operands: List<Expr> = emptyList()

    private fun readsMemory(e: Expr): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n -> if (n is Expr.Load) found = true; null }
        return found
    }

    /** 被 API 之外有副作用的语句用到的值(沿定义与 phi 入边传递)。API 自己的调用、写入不算：它们会被整体换掉 */
    private fun liveValues(g: SsaFunction): Set<SsaValue> {
        val live = HashSet<SsaValue>(); val work = ArrayDeque<SsaValue>()
        fun mark(e: Expr?) { if (e != null) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && live.add(n.value)) work.add(n.value); null } }
        for (blk in g.blocks.values) for (st in blk.stmts) when (st) {
            is Stmt.Store -> if (!ignorable(st)) { mark(st.target); mark(st.value) }
            is Stmt.Branch -> mark(st.cond)
            is Stmt.Call -> if (st.site !in sites && !runtime(st.site)) { (argLocs(st.site) ?: abi.allJavaParamLocs).forEach { mark(st.site.env[it]) }; mark(st.site.indirect) }
            is Stmt.Return -> st.env.values.forEach(::mark)
            is Stmt.Intrinsic -> st.args.forEach(::mark)
            else -> {}
        }
        operands.forEach(::mark)
        while (work.isNotEmpty()) { val v = work.removeFirst(); mark(v.def); v.phiInputs?.values?.forEach(::mark) }
        return live
    }

    private fun merge(g: SsaFunction, a: Long, b: Long): SsaFunction {
        val tailA = LinkedHashSet<Long>(); val tailB = LinkedHashSet<Long>()
        val blockPair = HashMap<Long, Long>()                      // 段首对应
        val headA = HashMap<Long, Long>(); val headB = HashMap<Long, Long>()   // 块 → 所在段的段首
        val posA = HashMap<SsaValue, Int>(); val posB = HashMap<SsaValue, Int>()
        val valuePair = HashMap<SsaValue, SsaValue>(); val valueBack = HashMap<SsaValue, SsaValue>()
        val sitePair = HashMap<CallSite, CallSite>()
        /** 尾部之外定义、两边用到的值 */
        val outer = LinkedHashMap<SsaValue, SsaValue>(); val outerBack = HashMap<SsaValue, SsaValue>()
        val rejoins = ArrayList<Triple<Long, Long, Long>>()   // 汇合块、A 侧段尾、B 侧段尾
        val detachedReturns = ArrayList<Triple<Long, Long, Stmt.Return>>()  // A 侧落入共享纯返回块时，改线前物化到 A 段尾
        // 尾部里算的值；起点上的 phi 是尾部之外的值，尾部内部汇合块上的 phi 是尾部里的(成对配好)
        fun inTail(v: SsaValue, tail: Set<Long>) = v.block in tail && !(v.isPhi && (v.block == a || v.block == b))
        val endPair = HashMap<Long, Long>()      // 已比较完的段尾 A → B
        val live = liveValues(g)
        val compared = HashSet<Pair<SsaValue, SsaValue>>()

        fun isPureCopyExpr(e: Expr): Boolean = when (e) {
            is Expr.Use, is Expr.Const, is Expr.Entry -> true
            is Expr.Trunc -> isPureCopyExpr(e.a)
            is Expr.Ext -> isPureCopyExpr(e.a)
            else -> false
        }

        fun readsThreadMemory(e: Expr, seen: HashSet<SsaValue> = HashSet()): Boolean {
            var found = false
            SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Entry && TargetAbi.isThread(n.loc)) found = true
                else if (n is Expr.Use && seen.add(n.value)) {
                    if (n.value.def?.let { readsThreadMemory(it, seen) } == true) found = true
                }
                if (n is Expr.Use) n else null
            }
            return found
        }

        fun isSafepointBranch(st: Stmt.Branch, blk: SsaBlock): Boolean =
            !compareAllStores && st.taken !in g.blocks && st.fallthrough in blk.instructions && readsThreadMemory(st.cond)

        /** If `from` falls through to a shared pure terminal `Return` block `s`
         *  (only phis / pure copies / ignorable SVM epilogue safepoints + `Stmt.Return`),
         *  evaluate `s`'s `Stmt.Return` along incoming edge `from -> s`, aligning its
         *  return locations with `peerKeys` when dropping an unused `xmm0`. */
        fun sharedTerminalReturn(from: Long, peerKeys: Set<Loc>): Pair<Long, Stmt.Return>? {
            val s = g.blocks.getValue(from).succ.singleOrNull() ?: return null
            if (s == a || s == b || s in tailA || s in tailB) return null
            val blk = g.blocks[s] ?: return null
            if (blk.pred.size <= 1 || blk.succ.isNotEmpty()) return null
            val ret = blk.stmts.lastOrNull() as? Stmt.Return ?: return null
            if (blk.stmts.dropLast(1).any { st ->
                    when (st) {
                        is Stmt.Assign -> false
                        is Stmt.Store -> compareAllStores || !readsThreadMemory(st.target)
                        is Stmt.Branch -> !isSafepointBranch(st, blk)
                        else -> true
                    }
                }) return null
            val phiMap = HashMap<SsaValue, Expr>()
            for (p in blk.phis) {
                phiMap[p] = p.phiInputs?.get(from) ?: return null
            }
            var ok = true
            fun subst(e: Expr, seen: MutableSet<SsaValue>): Expr = SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Use && n.value.block == s) {
                    val v = n.value
                    if (!seen.add(v)) { ok = false; return@rewrite null }
                    val rep = if (v.isPhi) {
                        val inp = phiMap[v]
                        if (inp == null) { ok = false; return@rewrite null }
                        inp
                    } else {
                        val d = v.def
                        if (d == null || !isPureCopyExpr(d)) { ok = false; return@rewrite null }
                        subst(d, seen)
                    }
                    seen.remove(v)
                    rep
                } else null
            }
            val rax = g.abi.intRetLoc; val fp = g.abi.fpRetLoc
            val retEnv = if (ret.env.keys == setOf(rax, fp) && peerKeys == setOf(rax))
                ret.env.filterKeys { it == rax } else ret.env
            val env = LinkedHashMap<Loc, Expr>()
            for ((loc, e) in retEnv) {
                val sub = subst(e, HashSet())
                if (!ok) return null
                var leaked = false
                SsaBuilder.rewrite(sub) { n -> if (n is Expr.Use && n.value.block == s) leaked = true; null }
                if (leaked) return null
                env[loc] = sub
            }
            return s to ret.copy(env = env)
        }

        fun pairValues(x: SsaValue, y: SsaValue) {
            val px = valuePair[x]; val py = valueBack[y]
            if (px != null || py != null) { if (px !== y || py !== x) throw Fail("value pairing ${x.name}/${y.name}"); return }
            valuePair[x] = y; valueBack[y] = x
        }
        fun same(ea: Expr, eb: Expr) {
            val x = canon(ea); val y = canon(eb)
            if (x.width != y.width) throw Fail("width $x / $y")
            when {
                x is Expr.Use && y is Expr.Use -> {
                    val vx = x.value; val vy = y.value
                    val inA = inTail(vx, tailA); val inB = inTail(vy, tailB)
                    when {
                        // 两边都在尾部里算：定义的位置(段、之前的副作用条数)对应，定义递归相同
                        inA && inB -> {
                            if (valuePair[vx] == null && valueBack[vy] == null) {
                                if (vx.isPhi || vy.isPhi) throw Fail("unpaired phi ${vx.name}/${vy.name}")
                                if (blockPair[headA[vx.block]] != headB[vy.block] || posA[vx] != posB[vy]) throw Fail("definition place ${vx.name}/${vy.name}")
                                pairValues(vx, vy)
                                val dp = vx.def ?: throw Fail("no definition"); val dq = vy.def ?: throw Fail("no definition")
                                if (dp is Expr.Unknown || dq is Expr.Unknown) throw Fail("unknown value used")
                                same(dp, dq)
                            } else pairValues(vx, vy)
                        }
                        // A 在尾部里算、B 在尾部之前算：定义递归相同即可(合并后两条路径都走 A 的计算)。
                        // 定义里读内存时，A 的读取要在尾部第一条副作用之前：B 的读取与尾部起点之间只有 API 自己的调用
                        // 和对新对象的写入，用户可见的内存没变，两次读到的相同
                        inA -> {
                            if (!compared.add(vx to vy)) return
                            val dp = vx.def ?: throw Fail("no definition"); val dq = vy.def ?: throw Fail("no definition ${vy.name}")
                            if (dp is Expr.Unknown || dq is Expr.Unknown) throw Fail("unknown value used")
                            if (compareAllStores && readsMemory(dp)) throw Fail("memory read defined outside one tail")
                            if (readsMemory(dp) && (posA[vx] ?: -1) != 0) throw Fail("memory read after tail effects ${vx.name}")
                            same(dp, dq)
                        }
                        inB -> throw Fail("scope ${vx.name}/${vy.name}")
                        else -> {
                            val px = outer[vx]; val py = outerBack[vy]
                            if (px != null || py != null) { if (px !== vy || py !== vx) throw Fail("outer pairing ${vx.name}/${vy.name}") }
                            else { outer[vx] = vy; outerBack[vy] = vx }
                        }
                    }
                }
                x is Expr.Const && y is Expr.Const -> if (x != y) throw Fail("const $x / $y")
                x is Expr.Entry && y is Expr.Entry -> if (x != y) throw Fail("entry $x / $y")
                x is Expr.Unary && y is Expr.Unary -> { if (x.op != y.op) throw Fail("op"); same(x.a, y.a) }
                x is Expr.Binary && y is Expr.Binary -> { if (x.op != y.op) throw Fail("op"); same(x.a, y.a); same(x.b, y.b) }
                x is Expr.Trunc && y is Expr.Trunc -> same(x.a, y.a)
                x is Expr.Ext && y is Expr.Ext -> { if (x.signed != y.signed) throw Fail("ext"); same(x.a, y.a) }
                x is Expr.Insert && y is Expr.Insert -> { same(x.a, y.a); same(x.b, y.b) }
                x is Expr.Flags && y is Expr.Flags -> { if (x.kind != y.kind || x.operandWidth != y.operandWidth) throw Fail("flags"); same(x.a, y.a); same(x.b, y.b) }
                x is Expr.Cond && y is Expr.Cond -> { if (x.cc != y.cc) throw Fail("cc"); same(x.flags, y.flags) }
                x is Expr.Select && y is Expr.Select -> { same(x.cond, y.cond); same(x.yes, y.yes); same(x.no, y.no) }
                x is Expr.BoolToInt && y is Expr.BoolToInt -> same(x.cond, y.cond)
                x is Expr.Load && y is Expr.Load -> same(x.address, y.address)
                x is Expr.Float && y is Expr.Float -> { if (x.kind != y.kind || x.args.size != y.args.size) throw Fail("float"); x.args.zip(y.args).forEach { (p, q) -> same(p, q) } }
                x is Expr.CallResult && y is Expr.CallResult -> if (sitePair[x.call] !== y.call || x.loc != y.loc) throw Fail("call result")
                x is Expr.Caught && y is Expr.Caught -> if (sitePair[x.call] !== y.call) throw Fail("caught")
                else -> throw Fail("shape $x / $y")
            }
        }

        /** 从 x 起的直线段：唯一后继且后继只有这一个前驱的块连成一段 */
        fun chain(x: Long): List<Long> {
            val out = arrayListOf(x)
            while (out.size < 64) {
                val s = g.blocks.getValue(out.last()).succ.singleOrNull() ?: break
                val sb = g.blocks[s] ?: break
                if (sb.pred.size != 1 || s == a || s == b || s in out || s in tailA || s in tailB) break
                out.add(s)
            }
            return out
        }
        fun effects(blocks: List<Long>, head: Long, heads: HashMap<Long, Long>, pos: HashMap<SsaValue, Int>): List<Stmt> {
            val out = ArrayList<Stmt>(); var k = 0
            for (x in blocks) {
                heads[x] = head
                val blk = g.blocks.getValue(x)
                if (x != head && blk.phis.any { p -> p.phiInputs!!.values.distinct().size > 1 }) throw Fail("phi inside tail at 0x${x.toString(16)}")
                for (st in blk.stmts) when {
                    st is Stmt.Assign -> pos[st.value] = k
                    st is Stmt.Store && ignorable(st) -> {}
                    st is Stmt.Branch && isSafepointBranch(st, blk) -> {}
                    else -> { out.add(st); k++ }
                }
            }
            return out
        }

        val todo = ArrayDeque(listOf(a to b))
        blockPair[a] = b
        val deferrals = HashMap<Long, Int>()
        while (todo.isNotEmpty()) {
            val (xa, xb) = todo.removeFirst()
            // 尾部内部的汇合块：等它的前驱都比较完，再把两边的 phi 配成对
            val ma = g.blocks.getValue(xa)
            if (xa != a && ma.pred.size > 1) {
                if (ma.pred.any { it !in endPair }) {
                    if ((deferrals.merge(xa, 1, Int::plus) ?: 0) > 64 || ma.pred.any { it !in tailA && it !in blockPair.keys && todo.none { t -> t.first == it } && it !in endPair }) throw Fail("merge 0x${xa.toString(16)} entered from outside the tail")
                    todo.addLast(xa to xb); continue
                }
                val mb = g.blocks.getValue(xb)
                if (ma.pred.map { endPair.getValue(it) }.toSet() != mb.pred.toSet()) throw Fail("merge predecessors differ at 0x${xa.toString(16)}")
                val used = HashSet<SsaValue>()
                for (pa in ma.phis) {
                    if (pa !in live) continue
                    // 逐个试 B 边的 phi：各对应前驱带进来的值相同。试配失败要把比较中登记的对应撤回
                    var matched: SsaValue? = null
                    for (pb in mb.phis) {
                        if (pb in used || pb.width != pa.width) continue
                        val snap = listOf(HashMap(valuePair), HashMap(valueBack), LinkedHashMap(outer), HashMap(outerBack), HashMap(sitePair), HashSet(compared))
                        val ok = try { for (q in ma.pred) same(pa.phiInputs!!.getValue(q), pb.phiInputs!![endPair.getValue(q)] ?: throw Fail("phi input")); true } catch (f: Fail) { false }
                        if (ok) { matched = pb; break }
                        @Suppress("UNCHECKED_CAST") run {
                            valuePair.clear(); valuePair.putAll(snap[0] as Map<SsaValue, SsaValue>); valueBack.clear(); valueBack.putAll(snap[1] as Map<SsaValue, SsaValue>)
                            outer.clear(); outer.putAll(snap[2] as Map<SsaValue, SsaValue>); outerBack.clear(); outerBack.putAll(snap[3] as Map<SsaValue, SsaValue>)
                            sitePair.clear(); sitePair.putAll(snap[4] as Map<CallSite, CallSite>); compared.clear(); compared.addAll(snap[5] as Set<Pair<SsaValue, SsaValue>>)
                        }
                    }
                    val pb = matched ?: throw Fail("no matching phi for ${pa.name} at 0x${xa.toString(16)}")
                    used.add(pb); pairValues(pa, pb)
                }
            }
            val ca = chain(xa); val cb = chain(xb)
            tailA.addAll(ca); tailB.addAll(cb)
            if (ca.any { it in tailB } || cb.any { it in tailA }) throw Fail("tails overlap")
            val sa = effects(ca, xa, headA, posA).toMutableList()
            val sb = effects(cb, xb, headB, posB).toMutableList()
            val la = ca.last(); val lb = cb.last()
            var virtualReturnA = false; var virtualReturnB = false
            if (sa.size != sb.size) {
                if (sb.size + 1 == sa.size && sa.lastOrNull() is Stmt.Return &&
                    sb.lastOrNull().let { it !is Stmt.Branch && it !is Stmt.Return && it !is Stmt.Terminate }) {
                    val peerKeys = (sa.last() as Stmt.Return).env.keys
                    sharedTerminalReturn(lb, peerKeys)?.let { (_, retB) ->
                        sb.add(retB)
                        virtualReturnB = true
                    }
                } else if (sa.size + 1 == sb.size && sb.lastOrNull() is Stmt.Return &&
                    sa.lastOrNull().let { it !is Stmt.Branch && it !is Stmt.Return && it !is Stmt.Terminate }) {
                    val peerKeys = (sb.last() as Stmt.Return).env.keys
                    sharedTerminalReturn(la, peerKeys)?.let { (sA, retA) ->
                        sa.add(retA)
                        virtualReturnA = true
                        detachedReturns.add(Triple(la, sA, retA))
                    }
                }
            }
            if (sa.size != sb.size) throw Fail("statement count at 0x${xa.toString(16)}/0x${xb.toString(16)}" +
                if (debug) "\n  A: ${sa.joinToString("\n     ")}\n  B: ${sb.joinToString("\n     ")}" else "")
            for ((p, q) in sa.zip(sb)) when {
                p is Stmt.Store && q is Stmt.Store -> { if (p.width != q.width) throw Fail("store width"); same(p.target, q.target); same(p.value, q.value) }
                p is Stmt.Call && q is Stmt.Call -> {
                    val cp = p.site; val cq = q.site
                    if (cp.target != cq.target) throw Fail("call target")
                    if ((cp.indirect == null) != (cq.indirect == null)) throw Fail("indirect")
                    cp.indirect?.let { same(it, cq.indirect!!) }
                    if (cp.handlers.isNotEmpty() || cq.handlers.isNotEmpty()) throw Fail("exception handlers")
                    if (runtime(cp) != runtime(cq)) throw Fail("runtime")
                    if (!runtime(cp)) {
                        val locs = argLocs(cp) ?: abi.allJavaParamLocs
                        for (l in locs) {
                            val ea = cp.env[l]; val eb = cq.env[l]
                            if ((ea == null) != (eb == null)) throw Fail("argument $l")
                            if (ea != null) same(ea, eb!!)
                        }
                    }
                    sitePair[cp] = cq
                }
                p is Stmt.Branch && q is Stmt.Branch -> same(p.cond, q.cond)
                p is Stmt.Return && q is Stmt.Return -> {
                    val rax = g.abi.intRetLoc; val fp = g.abi.fpRetLoc
                    val keys = when {
                        p.env.keys == q.env.keys -> p.env.keys
                        p.env.keys == setOf(rax, fp) && q.env.keys == setOf(rax) -> setOf(rax)
                        q.env.keys == setOf(rax, fp) && p.env.keys == setOf(rax) -> setOf(rax)
                        else -> throw Fail("return locations")
                    }
                    for (l in keys) same(p.env.getValue(l), q.env.getValue(l))
                }
                p is Stmt.Terminate && q is Stmt.Terminate -> {}
                p is Stmt.Intrinsic && q is Stmt.Intrinsic -> { if (p.name != q.name || p.args.size != q.args.size) throw Fail("intrinsic"); p.args.zip(q.args).forEach { (u, v) -> same(u, v) } }
                else -> throw Fail("statement kind ${p::class.simpleName}/${q::class.simpleName}")
            }
            // 段尾的后继一一对应：分支按跳转/顺序落下对应，其余至多一个后继
            endPair[la] = lb
            val ba = g.blocks.getValue(la); val bb = g.blocks.getValue(lb)
            val br = sa.lastOrNull() as? Stmt.Branch; val bq = sb.lastOrNull() as? Stmt.Branch
            val succA = if (virtualReturnA) emptyList() else ba.succ
            val succB = if (virtualReturnB) emptyList() else bb.succ
            val succPairs = if (br != null) listOf(br.taken to bq!!.taken, br.fallthrough to bq.fallthrough)
                else { if (succA.size > 1 || succB.size != succA.size) throw Fail("successors"); succA.zip(succB) }
            for ((na, nb) in succPairs) {
                // 跳出方法本体(运行时桩)：两边跳到同一处即可
                if (na !in g.blocks || nb !in g.blocks) { if (na != nb) throw Fail("different targets outside the method"); continue }
                if (na == nb) {
                    if (na in tailA || na in tailB) throw Fail("loop back into tail")
                    rejoins.add(Triple(na, la, lb)); continue
                }
                if (compareAllStores) {
                    // Register-only edge blocks may exist on just one side of
                    // a duplicated continuation. Follow only canonical copies,
                    // without discarding loads, arithmetic, stores or calls.
                    fun copies(start: Long, predecessor: Long): Pair<Long, List<Long>> {
                        var at = start; var from = predecessor
                        val path = ArrayList<Long>()
                        while (path.size < 16) {
                            val block = g.blocks[at] ?: break
                            if (at == a || at == b || at in path || at in tailA || at in tailB ||
                                block.pred.toList() != listOf(from) || block.succ.size != 1 ||
                                block.stmts.any { it !is Stmt.Assign }) break
                            val values = block.phis + block.stmts.filterIsInstance<Stmt.Assign>().map { it.value }
                            if (values.any { v ->
                                    val canonical = canon(Expr.Use(v))
                                    canonical !is Expr.Use || canonical.value.block == at
                                }) break
                            path.add(at); from = at; at = block.succ.single()
                        }
                        return at to path
                    }
                    val (joinA, copiesA) = copies(na, la)
                    val (joinB, copiesB) = copies(nb, lb)
                    if (joinA == joinB && (copiesA.isNotEmpty() || copiesB.isNotEmpty())) {
                        if (joinA in tailA || joinA in tailB || copiesA.any { it in copiesB }) throw Fail("copy edges overlap")
                        tailA.addAll(copiesA); tailB.addAll(copiesB)
                        rejoins.add(Triple(joinA, copiesA.lastOrNull() ?: la, copiesB.lastOrNull() ?: lb))
                        continue
                    }
                }
                val known = blockPair[na]
                if (known != null) { if (known != nb) throw Fail("block pairing"); continue }
                if (na in tailB || nb in tailA || na == b || nb == a || blockPair.containsValue(nb)) throw Fail("tails overlap")
                if (tailA.size > 200) throw Fail("tail too long")
                blockPair[na] = nb; todo.add(na to nb)
            }
        }
        // 两段尾部只能从各自起点进入
        for (x in tailA) if (x != a && g.blocks.getValue(x).pred.any { it !in tailA }) throw Fail("tail A entered from outside at 0x${x.toString(16)}")
        for (x in tailB) if (x != b && g.blocks.getValue(x).pred.any { it !in tailB }) throw Fail("tail B entered from outside at 0x${x.toString(16)}")
        // 汇合块：两边带进来的、之后还有用的值对应
        for ((m, pa, pb) in rejoins) for (p in g.blocks.getValue(m).phis) {
            if (p !in live) continue
            val ia = p.phiInputs!![pa] ?: throw Fail("phi input"); val ib = p.phiInputs!![pb] ?: throw Fail("phi input")
            same(ia, ib)
        }
        return rewire(g, a, b, tailA, tailB, outer, rejoins, detachedReturns)
    }

    // ---------------------------------------------------------------- 支配

    private fun dominates(g: SsaFunction, a: Long, b: Long): Boolean {
        var x: Long? = b; var n = 0
        while (x != null && n++ < 100000) { if (x == a) return true; val up = g.blocks[x]?.idom; if (up == x) return false; x = up }
        return false
    }

    private fun commonDominator(g: SsaFunction, blocks: Collection<Long>): Long? {
        fun chain(b: Long): List<Long> { val out = ArrayList<Long>(); var x: Long? = b; while (x != null && x !in out) { out.add(x); x = g.blocks[x]?.idom?.takeIf { it != x } }; return out }
        val chains = blocks.map(::chain)
        return chains.firstOrNull()?.firstOrNull { d -> chains.all { d in it } }
    }

    /** 后支配：只通向终止(抛出)的块不参与；返回块连到虚拟出口(与 ApiRegions 的相同) */
    private fun postDominators(g: SsaFunction): Map<Long, Set<Long>> {
        val exits = g.blocks.values.filter { b -> b.stmts.any { it is Stmt.Return } }.map { it.start }.toSet()
        val reach = HashSet<Long>(exits); var changed = true
        while (changed) { changed = false; for (b in g.blocks.values) if (b.start !in reach && b.succ.any { it in reach }) { reach.add(b.start); changed = true } }
        val pdom = HashMap<Long, Set<Long>>()
        for (b in reach) pdom[b] = if (b in exits) setOf(b) else reach
        changed = true
        while (changed) {
            changed = false
            for (b in reach) {
                if (b in exits) continue
                val succ = g.blocks.getValue(b).succ.filter { it in reach }
                if (succ.isEmpty()) continue
                val meet = succ.map { pdom.getValue(it) }.reduce { x, y -> x intersect y } + b
                if (meet != pdom[b]) { pdom[b] = meet; changed = true }
            }
        }
        return pdom
    }

    // ---------------------------------------------------------------- 切块

    /** 块里第 index 条语句(调用)连同它的结果赋值之后还有语句：从那里切成两块，返回新函数与后半块 */
    fun splitAfter(g: SsaFunction, home: Long, index: Int): Pair<SsaFunction, Long>? {
        val blk = g.blocks.getValue(home)
        val callAddress = blk.stmts[index].address
        var k = index + 1
        while (k < blk.stmts.size && blk.stmts[k] is Stmt.Assign && blk.stmts[k].address == callAddress) k++
        if (k >= blk.stmts.size) return null
        val start = blk.stmts[k].address
        if (start <= callAddress || start in g.blocks || start !in blk.instructions) return null
        val first = SsaBlock(home, blk.instructions.filter { it < start })
        val second = SsaBlock(start, blk.instructions.filter { it >= start })
        first.phis.addAll(blk.phis); first.pred.addAll(blk.pred); first.stmts.addAll(blk.stmts.take(k)); first.succ.add(start)
        second.stmts.addAll(blk.stmts.drop(k)); second.succ.addAll(blk.succ); second.pred.add(home)
        for (st in second.stmts) if (st is Stmt.Assign) st.value.block = start
        for (sx in blk.succ) g.blocks[sx]?.let { nb ->
            val preds = nb.pred.map { if (it == home) start else it }
            nb.pred.clear(); nb.pred.addAll(preds)
            for (p in nb.phis) p.phiInputs!!.remove(home)?.let { p.phiInputs!![start] = it }
        }
        val blocks = LinkedHashMap<Long, SsaBlock>()
        for ((key, b) in g.blocks) if (key == home) { blocks[home] = first; blocks[start] = second } else blocks[key] = b
        computeDominators(g.entry, blocks)
        log("split 0x${home.toString(16)} at 0x${start.toString(16)}")
        return SsaFunction(g.entry, blocks, g.values, g.unsupported, g.abi) to start
    }

    // ---------------------------------------------------------------- 改线

    private fun rewire(g: SsaFunction, a: Long, b: Long, tailA: Set<Long>, tailB: Set<Long>,
                       outer: Map<SsaValue, SsaValue>, rejoins: List<Triple<Long, Long, Long>>,
                       detachedReturns: List<Triple<Long, Long, Stmt.Return>> = emptyList()): SsaFunction {
        val ba = g.blocks.getValue(a); val bb = g.blocks.getValue(b)
        val redirected = bb.pred.toList()
        if (redirected.isEmpty()) throw Fail("tail B has no predecessor")
        // B 侧的值在改线的那条边上是什么
        fun onEdge(y: SsaValue, p: Long): Expr = if (y.isPhi && y.block == b) (y.phiInputs!![p] ?: throw Fail("phi input of ${y.name}")) else Expr.Use(y)
        // 可能失败的检查都在改写之前做完
        val edges = outer.filter { (x, y) -> x !== y }.mapValues { (_, y) -> redirected.associateWith { p -> onEdge(y, p) } }
        for ((la, s, retA) in detachedReturns) {
            val blkA = g.blocks.getValue(la)
            blkA.succ.remove(s)
            blkA.stmts.add(retA)
            g.blocks[s]?.let { blkS ->
                blkS.pred.remove(la)
                for (p in blkS.phis) p.phiInputs!!.remove(la)
            }
        }
        var nextId = g.values.maxOf { it.id } + 1
        val values = ArrayList(g.values)
        val replace = HashMap<SsaValue, SsaValue>()
        for ((x, y) in outer) {
            if (x === y) continue
            val e = edges.getValue(x)
            if (x.isPhi && x.block == a) { for (p in redirected) x.phiInputs!![p] = e.getValue(p); continue }
            val nx = SsaValue(nextId++, x.loc, x.width, a, a)
            nx.phiInputs = LinkedHashMap<Long, Expr>().also { m -> for (q in ba.pred) m[q] = Expr.Use(x); for (p in redirected) m[p] = e.getValue(p) }
            ba.phis.add(nx); values.add(nx); replace[x] = nx
        }
        // 起点原有、两边没有对应起来的 phi：尾部没用到
        for (p in ba.phis) if (redirected.any { it !in p.phiInputs!! }) for (q in redirected) p.phiInputs!!.putIfAbsent(q, Expr.Unknown("merged tail", p.width))
        if (replace.isNotEmpty()) {
            fun sub(e: Expr) = SsaBuilder.rewrite(e) { n -> if (n is Expr.Use) (canon(n) as? Expr.Use)?.value?.let(replace::get)?.let { Expr.Use(it) } else null }
            for (x in tailA) {
                val blk = g.blocks.getValue(x)
                if (x != a) for (p in blk.phis) p.phiInputs!!.replaceAll { _, e -> sub(e) }
                for (st in blk.stmts) if (st is Stmt.Assign) st.value.def = st.value.def?.let(::sub)
                blk.stmts.replaceAll { st -> when (st) {
                    is Stmt.Store -> st.copy(target = sub(st.target), value = sub(st.value))
                    is Stmt.Branch -> st.copy(cond = sub(st.cond))
                    is Stmt.Return -> st.copy(env = st.env.mapValues { sub(it.value) })
                    is Stmt.Call -> { st.site.env = st.site.env.mapValues { sub(it.value) }; st.site.indirect = st.site.indirect?.let(::sub); st }
                    is Stmt.Intrinsic -> st.copy(args = st.args.map(::sub))
                    else -> st
                } }
            }
            for ((m, pa, _) in rejoins) for (p in g.blocks.getValue(m).phis) p.phiInputs!![pa]?.let { p.phiInputs!![pa] = sub(it) }
        }
        // 改线：通向 b 的边改到 a
        for (p in redirected) {
            val blk = g.blocks.getValue(p)
            val succ = blk.succ.map { if (it == b) a else it }
            blk.succ.clear(); blk.succ.addAll(succ)
            blk.stmts.replaceAll { st -> if (st is Stmt.Branch) st.copy(taken = if (st.taken == b) a else st.taken, fallthrough = if (st.fallthrough == b) a else st.fallthrough) else st }
            ba.pred.add(p)
        }
        bb.pred.clear()
        // 去掉不可达的块
        val reach = HashSet<Long>(); val todo = ArrayDeque(listOf(g.entry))
        while (todo.isNotEmpty()) { val x = todo.removeFirst(); if (x in g.blocks && reach.add(x)) todo.addAll(g.blocks.getValue(x).succ) }
        val blocks = LinkedHashMap<Long, SsaBlock>()
        for ((k, v) in g.blocks) if (k in reach) blocks[k] = v
        for (blk in blocks.values) {
            blk.pred.retainAll(reach)
            for (p in blk.phis) p.phiInputs!!.keys.retainAll(blk.pred)
        }
        computeDominators(g.entry, blocks)
        return SsaFunction(g.entry, blocks, values, g.unsupported, g.abi)
    }

    fun computeDominators(entry: Long, blocks: Map<Long, SsaBlock>) {
        val rpo = ArrayList<Long>(); val seen = HashSet<Long>()
        fun dfs(x: Long) { if (!seen.add(x)) return; for (s in blocks.getValue(x).succ) if (s in blocks) dfs(s); rpo.add(x) }
        dfs(entry); rpo.reverse()
        val index = rpo.withIndex().associate { it.value to it.index }
        val idom = HashMap<Long, Long>(); idom[entry] = entry
        fun intersect(p: Long, q: Long): Long {
            var x = p; var y = q
            while (x != y) { while (index.getValue(x) > index.getValue(y)) x = idom.getValue(x); while (index.getValue(y) > index.getValue(x)) y = idom.getValue(y) }
            return x
        }
        var changed = true
        while (changed) {
            changed = false
            for (x in rpo) {
                if (x == entry) continue
                val preds = blocks.getValue(x).pred.filter { it in idom }
                if (preds.isEmpty()) continue
                var d = preds.first()
                for (p in preds.drop(1)) d = intersect(p, d)
                if (idom[x] != d) { idom[x] = d; changed = true }
            }
        }
        for ((x, blk) in blocks) blk.idom = if (x == entry) null else idom[x]
    }
}
