package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Recognize a complete inflated monitor protocol, never a partial slow exit.
 * Deliberately accepts only acyclic, single-entry protocols with one continuation.
 * Other layouts, reentry shapes and unproved captured values remain unsupported. */
internal class MonitorFastPaths(private val flow: NativeValueFlow,
                                private val calls: MutableMap<CallSite, CorePipeline.ResolvedCall>,
                                private val abi: TargetAbi = flow.abi) {
    private val proof = MonitorLayout.Proof(abi.intArg(0))
    private fun root(e: Expr) = proof.root(e)
    private fun low(e: Expr, width: Int = 4) = proof.low(e, width)
    private fun constant(e: Expr, n: Long, width: Int = 4) = (low(e, width) as? Expr.Const)?.let {
        if (width == 4) it.value.toInt() == n.toInt() else it.value == n
    } == true
    private fun trace(text: String) { if (System.getenv("NIA_MONITOR_DEBUG") == "1") io.vlinx.logging.Logger.INFO("monitor-fast $text") }
    private fun snapshot(e: Expr, width: Int): Expr? {
        val seen = hashSetOf<SsaValue>()
        fun visit(x: Expr): Expr? = when (x) {
            is Expr.Use -> if (!seen.add(x.value)) null else {
                val d = x.value.def
                var core = d
                while (core is Expr.Ext || core is Expr.Trunc) core = if (core is Expr.Ext) core.a else (core as Expr.Trunc).a
                if (core is Expr.Load) x else if (d is Expr.Use || d is Expr.Ext || d is Expr.Trunc || d is Expr.Entry || d is Expr.Const) visit(d) else x
            }
            is Expr.Ext -> if (x.a.width >= width) visit(x.a) else null
            is Expr.Trunc -> if (x.width >= width) visit(x.a) else null
            is Expr.Entry, is Expr.Const -> x
            else -> null
        }
        return visit(e)
    }
    private fun sameLow(a: Expr, b: Expr, width: Int = 4): Boolean = snapshot(a, width)?.let { it == snapshot(b, width) } == true
    private fun decodedValue(e: Expr): Expr? {
        val (base, offset) = proof.address(e) ?: return null
        if (offset != 0L) return null
        val add = base as? Expr.Binary ?: return null
        if (add.op != BinOp.ADD || !TargetAbi.isHeapBaseEntry(add.a)) return null
        val mul = root(add.b) as? Expr.Binary ?: return null
        if (mul.op != BinOp.MUL || !constant(mul.b, 8, 8)) return null
        return mul.a
    }
    private fun field(e: Expr, pointer: Expr, offset: Long, width: Int): Boolean {
        val load = low(e, width) as? Expr.Load ?: return false
        if (load.width != width) return false
        val (base, off) = proof.address(load.address) ?: return false
        val index = decodedValue(base) ?: return false
        return off == offset && sameLow(index, pointer)
    }
    private fun monitor(e: Expr, obj: Expr, offset: Long): Boolean {
        val load = low(e) as? Expr.Load ?: return false
        val (base, off) = proof.address(load.address) ?: return false
        return load.width == 4 && off == offset && MonitorIdentity.same(base, obj)
    }
    fun collapse(initial: SsaFunction, profile: RuntimeMonitorProfile, lockSlot: (Expr) -> Long?): SsaFunction {
        var g = initial
        // Exit first: a partial exit is never independently emitted as Java unlock.
        for (site in calls.keys.toList()) if (site.target == profile.signalExit) {
            val obj = site.env[abi.intArg(0)] ?: continue
            if (site.handlers.isNotEmpty()) continue
            val slot = lockSlot(obj) ?: continue
            val home = g.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === site } } ?: continue
            var ancestor = home.idom
            while (ancestor != null) {
                val block = g.blocks[ancestor] ?: break
                val next = block.idom
                val replacement = exit(g, block, site, obj, slot, profile)
                if (replacement != null) { g = replacement; break }
                ancestor = next
            }
        }
        for (site in calls.keys.toList()) if (site.target == profile.enter && calls[site]?.delegation == "monitor-enter") {
            val obj = calls.getValue(site).args.singleOrNull() ?: continue
            val slot = lockSlot(obj) ?: continue
            val home = g.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === site } } ?: continue
            var ancestor = home.idom
            while (ancestor != null) {
                val b = g.blocks[ancestor] ?: break; val next = b.idom
                val replacement = enter(g, b, site, obj, slot, profile)
                if (replacement != null) { g = replacement; break }
                ancestor = next
            }
        }
        return g
    }

    /** Only a terminal EQ/NE comparison; no other branch may hide in the block. */
    private data class Test(val value: Expr, val constant: Long, val equal: Long, val other: Long, val width: Int)
    private fun test(b: SsaBlock): Test? {
        val br = b.stmts.filterIsInstance<Stmt.Branch>().singleOrNull() ?: return null
        if (b.stmts.lastOrNull() !== br || b.succ != setOf(br.taken, br.fallthrough)) return null
        val c = root(br.cond) as? Expr.Cond ?: return null
        if (c.cc !in setOf(Cc.E, Cc.NE)) return null
        val f = root(c.flags) as? Expr.Flags ?: return null
        var value = f.a
        val n = when (f.kind) {
            FlagKind.CMP -> (low(f.b, f.operandWidth) as? Expr.Const)?.value ?: run {
                val left = low(f.a, f.operandWidth) as? Expr.Const ?: return null
                value = f.b; left.value
            }
            FlagKind.TEST -> if (sameLow(f.a, f.b, f.operandWidth)) 0L else return null
            else -> return null
        }
        return Test(value, n, if (c.cc == Cc.E) br.taken else br.fallthrough,
            if (c.cc == Cc.E) br.fallthrough else br.taken, f.operandWidth)
    }
    private fun operation(site: CallSite, obj: Expr, enter: Boolean): CorePipeline.ResolvedCall {
        val kind = if (enter) "monitor-enter" else "monitor-exit"
        return CorePipeline.ResolvedCall(CoreSignature("java.lang.Object", "<$kind>", listOf("java.lang.Object"), "void", true, true),
            listOf(obj), site, null, kind)
    }
    private fun privateRegion(g: SsaFunction, entry: Long, exit: Long): Set<Long>? {
        val region = linkedSetOf<Long>(); val active = hashSetOf<Long>()
        fun visit(id: Long): Boolean {
            if (id == exit) return true
            if (id in active) return false
            if (id in region) return true
            val b = g.blocks[id] ?: return false
            if (b.succ.isEmpty() || b.stmts.any { it is Stmt.Return || it is Stmt.Terminate || it is Stmt.Intrinsic }) return false
            active.add(id); region.add(id)
            if (!b.succ.all(::visit)) return false
            active.remove(id); return true
        }
        if (!visit(entry) || region.any { id -> id != entry && g.blocks.getValue(id).pred.any { it !in region } }) return null
        return region
    }
    private fun linear(g: SsaFunction, start: Long, stop: Long? = null): List<SsaBlock>? {
        val out = arrayListOf<SsaBlock>(); var at = start
        while (out.size < 32) {
            val b = g.blocks[at] ?: return null
            if (out.any { it.start == at }) return null
            out.add(b)
            if (at == stop) return out
            if (b.stmts.any { it is Stmt.Branch } || b.succ.size != 1) return out
            at = b.succ.single()
        }
        return null
    }
    /** Compilers duplicate result-register copies after each release edge.
     * Follow only copies of saved values; an actual field read is a continuation
     * effect and must remain after the Java monitor boundary. */
    private fun continuation(g: SsaFunction, start: Long): Pair<Long, Set<Long>>? {
        fun copy(e: Expr): Boolean = when (e) {
            is Expr.Use, is Expr.Entry, is Expr.Const -> true
            is Expr.Ext -> copy(e.a)
            is Expr.Trunc -> copy(e.a)
            else -> false
        }
        val through = linkedSetOf<Long>(); var at = start
        repeat(32) {
            val b = g.blocks[at] ?: return null
            if (b.succ.size != 1 || b.stmts.any { it !is Stmt.Assign || it.value.def?.let(::copy) != true })
                return at to through
            if (!through.add(at)) return null
            at = b.succ.single()
        }
        return null
    }

    private fun storeField(st: Stmt.Store, pointer: Expr, offset: Long, width: Int): Boolean =
        st.width == width && field(Expr.Load(st.target, width), pointer, offset, width)

    private fun exit(g: SsaFunction, b: SsaBlock, partial: CallSite, obj: Expr, slot: Long, p: RuntimeMonitorProfile): SsaFunction? {
        val t = test(b) ?: return null
        if (t.width != 4 || t.constant != 1L) return null
        val count = low(t.value) as? Expr.Load ?: return null
        val (base, off) = proof.address(count.address) ?: return null
        val monitor = decodedValue(base) ?: return null
        if (off != p.layout.countSlot || !monitor(monitor, obj, slot)) return null
        val yes = linear(g, t.equal) ?: return null
        val no = linear(g, t.other) ?: return null
        val join = yes.last().takeIf { it.start == no.last().start } ?: return null
        val again = test(join) ?: return null
        if (again.width != 4 || again.constant != 1L || !sameLow(again.value, t.value)) return null
        val (end, directCopies) = continuation(g, again.other) ?: return null
        val tailCopies = directCopies.toMutableSet()
        fun reachesEnd(start: Long): Boolean {
            val (target, copies) = continuation(g, start) ?: return false
            if (target != end) return false
            tailCopies.addAll(copies); return true
        }
        val ownerStores = yes.dropLast(1).flatMap { it.stmts }.filterIsInstance<Stmt.Store>()
        val decrementStores = no.dropLast(1).flatMap { it.stmts }.filterIsInstance<Stmt.Store>()
        if (ownerStores.size != 1 || !storeField(ownerStores.single(), monitor, p.layout.ownerSlot, 8) ||
            !constant(ownerStores.single().value, 0, 8) || decrementStores.size != 1) return null
        val dec = decrementStores.single()
        val subtract = low(dec.value) as? Expr.Binary ?: return null
        if (!storeField(dec, monitor, p.layout.countSlot, 4) || subtract.op != BinOp.SUB || subtract.width != 4 ||
            !sameLow(subtract.a, t.value) || !constant(subtract.b, 1)) return null
        val headBlock = g.blocks[again.equal] ?: return null
        val head = test(headBlock) ?: return null
        if (head.width != 4 || head.constant != 0L || !reachesEnd(head.equal) || !field(head.value, monitor, p.headSlot, 4)) return null
        val nextBlock = g.blocks[head.other] ?: return null
        val next = test(nextBlock) ?: return null
        if (next.width != 4 || next.constant != 0L || !reachesEnd(next.equal) || !field(next.value, head.value, p.queue.next, 4)) return null
        val statusBlock = g.blocks[next.other] ?: return null
        val status = test(statusBlock) ?: return null
        if (status.width != 4 || status.constant != 0L || !reachesEnd(status.equal) || !field(status.value, next.value, p.queue.status, 4)) return null
        val mode = partial.env[abi.intArg(1)] ?: return null
        if (!constant(mode, p.signalMode.toLong())) {
            // setne followed by byte/dword extensions is 1 on this exact
            // nonzero-status edge. A separately reloaded status is not proof.
            var byte = root(mode); var needed = 4
            repeat(16) {
                byte = when (val x = byte) {
                    is Expr.Ext -> {
                        if (x.signed || x.width < needed) return null
                        needed = minOf(needed, x.a.width); root(x.a)
                    }
                    is Expr.Trunc -> { if (x.width < needed) return null; root(x.a) }
                    is Expr.Insert -> { if (needed > x.b.width) return null; root(x.b) }
                    else -> return@repeat
                }
            }
            val boolean = byte as? Expr.BoolToInt ?: return null
            val condition = root(boolean.cond) as? Expr.Cond ?: return null
            val flags = root(condition.flags) as? Expr.Flags ?: return null
            if (p.signalMode != 1 || condition.cc != Cc.NE || flags.kind != FlagKind.TEST || flags.operandWidth != 4 ||
                !sameLow(flags.a, flags.b) || !sameLow(flags.a, status.value)) return null
        }
        val signalBlocks = linear(g, status.other, end)?.takeWhile { it.start != end } ?: return null
        if (signalBlocks.isEmpty() || signalBlocks.last().succ != setOf(end)) return null
        val region = privateRegion(g, b.start, end) ?: return null
        val expected = setOf(b.start, join.start, headBlock.start, nextBlock.start, statusBlock.start) +
            yes.dropLast(1).map { it.start } + no.dropLast(1).map { it.start } + signalBlocks.map { it.start } + tailCopies
        if (region != expected) return null
        val regionCalls = region.flatMap { g.blocks.getValue(it).stmts }.filterIsInstance<Stmt.Call>()
        if (regionCalls.size != 1 || regionCalls.single().site !== partial) return null
        val stores = region.flatMap { g.blocks.getValue(it).stmts }.filterIsInstance<Stmt.Store>()
        if (stores.toSet() != (ownerStores + decrementStores).toSet()) return null
        val split = b.stmts.indexOfFirst { it is Stmt.Assign && field(Expr.Use(it.value), monitor, p.layout.countSlot, 4) }
        if (split < 0) return null
        // Memory reads in the removed slice must be these captured private
        // fields, not user work hidden between the release instructions.
        if (!safeAssignments(g, region, b.start, split) { load ->
                field(load, monitor, p.layout.countSlot, 4) || field(load, monitor, p.headSlot, 4) ||
                    field(load, head.value, p.queue.next, 4) || field(load, next.value, p.queue.status, 4)
            }) return null
        val site = CallSite(b.stmts[split].address, p.exit, null).also { it.env = mapOf(abi.intArg(0) to obj) }
        return MonitorRegionRewrite.replace(g, b.start, end, region, split, operation(site, obj, false), calls)?.also {
            trace("complete release ${b.start.toString(16)}: ${region.size} blocks")
        }
    }

    private fun safeAssignments(g: SsaFunction, region: Set<Long>, entry: Long, split: Int, allowed: (Expr.Load) -> Boolean): Boolean {
        // SSA uses remain snapshots. Inspect each removed definition once, not
        // the trees of already captured values defined before this region.
        for (id in region) for (st in g.blocks.getValue(id).stmts.drop(if (id == entry) split else 0)) if (st is Stmt.Assign) {
            var safe = true
            st.value.def?.let { def -> SsaBuilder.rewrite(def) { e ->
                if (e is Expr.Load && !allowed(e) || e is Expr.Binary && e.op in setOf(BinOp.SDIV, BinOp.SREM, BinOp.UDIV, BinOp.UREM) ||
                    e is Expr.Apply || e is Expr.Caught || e is Expr.Unknown) safe = false
                null
            } }
            if (!safe) return false
        }
        return true
    }

    private fun enter(g: SsaFunction, b: SsaBlock, full: CallSite, obj: Expr, slot: Long, p: RuntimeMonitorProfile): SsaFunction? {
        val t = test(b) ?: return null
        if (t.width != 4 || t.constant != 0L || !monitor(t.value, obj, slot)) return null
        val slow = g.blocks.values.singleOrNull { block -> block.stmts.any { it is Stmt.Call && it.site === full } } ?: return null
        if (slow.succ.size != 1) return null
        val end = slow.succ.single()
        val region = privateRegion(g, b.start, end) ?: return null
        val stores = region.flatMap { g.blocks.getValue(it).stmts }.filterIsInstance<Stmt.Store>()
        val cas = stores.singleOrNull() ?: return null
        val casOp = flow.instructions[cas.address]?.op
        if ((casOp != "lock cmpxchg" && casOp?.startsWith("cas") != true) || !storeField(cas, t.value, p.layout.ownerSlot, 8)) return null
        val choice = root(cas.value) as? Expr.Select ?: return null
        val cond = root(choice.cond) as? Expr.Cond ?: return null
        val flags = root(cond.flags) as? Expr.Flags ?: return null
        if (cond.cc != Cc.E || flags.kind != FlagKind.CMP || flags.operandWidth != 8 || !constant(flags.a, 0, 8) ||
            !field(flags.b, t.value, p.layout.ownerSlot, 8) || !field(choice.no, t.value, p.layout.ownerSlot, 8)) return null
        val token = root(choice.yes) as? Expr.Load ?: return null
        if (token.width != 8 || proof.address(token.address) != (Expr.Entry(abi.threadLoc, 8) to p.layout.threadTokenSlot)) return null
        val callList = region.flatMap { g.blocks.getValue(it).stmts }.filterIsInstance<Stmt.Call>()
        if (callList.size != 1 || callList.single().site !== full) return null
        // Enumerate each acyclic path. Only successful CAS or the complete
        // runtime call acquires; failed CAS must reach that call before joining.
        data class State(val at: Long, val acquired: Int, val monitorPresent: Boolean?, val ownerZero: Boolean?)
        val todo = ArrayDeque(listOf(State(b.start, 0, null, null)))
        var paths = 0
        while (todo.isNotEmpty()) {
            val state = todo.removeFirst()
            if (++paths > 128) return null
            if (state.at == end) { if (state.acquired != 1) return null; continue }
            val block = g.blocks.getValue(state.at)
            val owns = state.acquired + block.stmts.count { it is Stmt.Call }
            if (owns > 1) return null
            val br = block.stmts.filterIsInstance<Stmt.Branch>().singleOrNull()
            if (br == null) { if (block.succ.size != 1) return null; todo.add(state.copy(at = block.succ.single(), acquired = owns)); continue }
            val bt = test(block) ?: return null
            when {
                block.start == b.start -> {
                    todo.add(state.copy(at = bt.equal, monitorPresent = false)); todo.add(state.copy(at = bt.other, monitorPresent = true))
                }
                block.stmts.any { it === cas } -> {
                    val branchCond = root(br.cond) as? Expr.Cond ?: return null
                    if (state.monitorPresent != true || state.ownerZero != true || root(branchCond.flags) != flags || bt.width != 8) return null
                    todo.add(state.copy(at = bt.equal, acquired = owns + 1)); todo.add(state.copy(at = bt.other, acquired = owns))
                }
                bt.width == 8 && bt.constant == 0L && field(bt.value, t.value, p.layout.ownerSlot, 8) -> {
                    if (state.monitorPresent != true) return null
                    todo.add(state.copy(at = bt.equal, ownerZero = true)); todo.add(state.copy(at = bt.other, ownerZero = false))
                }
                else -> return null
            }
        }
        val split = b.stmts.indexOfFirst { it is Stmt.Assign && monitor(Expr.Use(it.value), obj, slot) }
        if (split < 0 || !safeAssignments(g, region, b.start, split) { load ->
                monitor(load, obj, slot) || field(load, t.value, p.layout.ownerSlot, 8) ||
                    load.width == 8 && proof.address(load.address) == (Expr.Entry(abi.threadLoc, 8) to p.layout.threadTokenSlot)
            }) return null
        val site = CallSite(b.stmts[split].address, p.enter, null).also { it.env = mapOf(abi.intArg(0) to obj) }
        return MonitorRegionRewrite.replace(g, b.start, end, region, split, operation(site, obj, true), calls)?.also {
            trace("complete acquire ${b.start.toString(16)}: ${region.size} blocks")
        }
    }
}
