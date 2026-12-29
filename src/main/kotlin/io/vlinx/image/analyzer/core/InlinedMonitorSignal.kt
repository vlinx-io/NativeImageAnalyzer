package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** The SVM signal operation can itself be inlined into a partial monitor exit.
 * This proves that private protocol only; it does not restore an inlined JDK API. */
internal object InlinedMonitorSignal {
    data class Result(val entry: Long, val headSlot: Long, val store: Stmt.Store,
                      val calls: Set<CallSite>, val blocks: Set<Long>)

    /** Learn the waiter field from an external signalNext implementation's
     * actual unpark argument, independently of the inline copy being proved. */
    fun waiterSlot(f: SsaFunction, queue: MonitorQueueLayout, unpark: Long, abi: TargetAbi = f.abi): Long? {
        val arg0 = abi.intArg(0)
        val p = MonitorLayout.Proof(arg0)
        val call = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
            .singleOrNull { it.site.target == unpark } ?: return null
        val arg = call.site.env[arg0] ?: return null
        val (node, waiter) = p.decodedSlot(arg)?.let(p::address) ?: return null
        val (head, next) = p.decodedSlot(node)?.let(p::address) ?: return null
        return waiter.takeIf { head == Expr.Entry(arg0, 8) && next == queue.next &&
            it >= 4 && it % 4 == 0L && it != queue.next && it != queue.status }
    }

    fun prove(flow: NativeValueFlow, f: SsaFunction, entry: Long, layout: MonitorLayout,
              queue: MonitorQueueLayout, waiter: Long, unpark: Long,
              abi: TargetAbi = f.abi, safepoint: (Long) -> Boolean): Result? =
        Proof(flow, f, layout, queue, waiter, unpark, abi, safepoint).run(entry)

    private class Proof(val flow: NativeValueFlow, val f: SsaFunction, val layout: MonitorLayout,
                        val queue: MonitorQueueLayout, val waiter: Long, val unpark: Long,
                        val abi: TargetAbi, val safepoint: (Long) -> Boolean) {
        val p = MonitorLayout.Proof(abi.intArg(1))
        fun root(e: Expr) = p.root(e)
        fun low(e: Expr, width: Int = 4) = p.low(e, width)
        fun constant(e: Expr, n: Long, width: Int = 4) = (low(e, width) as? Expr.Const)?.let {
            if (width == 4) it.value.toInt() == n.toInt() else it.value == n
        } == true
        fun snapshot(e: Expr, width: Int = 4): Expr? {
            val seen = hashSetOf<SsaValue>()
            fun visit(x: Expr): Expr? = when (x) {
                is Expr.Use -> if (!seen.add(x.value)) null else {
                    val d = x.value.def; var core = d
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
        fun same(a: Expr, b: Expr) = snapshot(a)?.let { it == snapshot(b) } == true
        fun encoded(value: Expr): Expr? {
            val (base, offset) = p.address(value) ?: return null
            val add = base as? Expr.Binary ?: return null
            if (offset != 0L || add.op != BinOp.ADD || !TargetAbi.isHeapBaseEntry(add.a)) return null
            val mul = root(add.b) as? Expr.Binary ?: return null
            return mul.a.takeIf { mul.op == BinOp.MUL && mul.width == 8 && constant(mul.b, 8, 8) }
        }
        fun field(value: Expr, owner: Expr, offset: Long): Boolean {
            val load = low(value) as? Expr.Load ?: return false
            val (base, off) = p.address(load.address) ?: return false
            return load.width == 4 && off == offset && encoded(base)?.let { same(it, owner) } == true
        }
        data class Zero(val value: Expr, val zero: Long, val nonzero: Long)
        fun zero(b: SsaBlock): Zero? {
            val br = b.stmts.filterIsInstance<Stmt.Branch>().singleOrNull() ?: return null
            if (b.stmts.lastOrNull() !== br || b.succ != setOf(br.taken, br.fallthrough)) return null
            val c = root(br.cond) as? Expr.Cond ?: return null
            val flags = root(c.flags) as? Expr.Flags ?: return null
            if (c.cc !in setOf(Cc.E, Cc.NE) || flags.operandWidth != 4 ||
                !(flags.kind == FlagKind.TEST && same(flags.a, flags.b) || flags.kind == FlagKind.CMP && constant(flags.b, 0))) return null
            return Zero(flags.a, if (c.cc == Cc.E) br.taken else br.fallthrough, if (c.cc == Cc.E) br.fallthrough else br.taken)
        }
        fun run(entry: Long): Result? {
            val headBlock = f.blocks[entry] ?: return null
            val head = zero(headBlock) ?: return null
            val load = low(head.value) as? Expr.Load ?: return null
            val (monitor, headSlot) = p.address(load.address) ?: return null
            if (load.width != 4 || headSlot < 4 || headSlot % 4 != 0L || p.monitorHubSlot(monitor) != layout.hubMonitorSlot) return null
            val nextBlock = f.blocks[head.nonzero] ?: return null
            val next = zero(nextBlock) ?: return null
            if (next.zero != head.zero || !field(next.value, head.value, queue.next)) return null
            val statusBlock = f.blocks[next.nonzero] ?: return null
            val status = zero(statusBlock) ?: return null
            if (status.zero != head.zero || !field(status.value, next.value, queue.status)) return null
            val atomic = f.blocks[status.nonzero] ?: return null
            val store = atomic.stmts.filterIsInstance<Stmt.Store>().singleOrNull() ?: return null
            val storeOp = flow.instructions[store.address]?.op
            if (store.width != 4 || (storeOp != "lock cmpxchg" && storeOp?.startsWith("cas") != true) ||
                !field(Expr.Load(store.target, 4), next.value, queue.status)) return null
            val select = root(store.value) as? Expr.Select ?: return null
            val cond = root(select.cond) as? Expr.Cond ?: return null
            val flags = root(cond.flags) as? Expr.Flags ?: return null
            val mask = low(select.yes) as? Expr.Binary ?: return null
            if (cond.cc != Cc.E || flags.kind != FlagKind.CMP || flags.operandWidth != 4 ||
                !field(flags.a, next.value, queue.status) || !field(flags.b, next.value, queue.status) ||
                !field(select.no, next.value, queue.status) || mask.op != BinOp.AND || mask.width != 4 ||
                !same(mask.a, flags.a) || !constant(mask.b, -2)) return null
            val branch = atomic.stmts.filterIsInstance<Stmt.Branch>().singleOrNull() ?: return null
            val branchCond = root(branch.cond) as? Expr.Cond ?: return null
            if (atomic.stmts.lastOrNull() !== branch || atomic.succ != setOf(branch.taken, branch.fallthrough) ||
                root(branchCond.flags) != flags || branchCond.cc !in setOf(Cc.E, Cc.NE)) return null
            val success = if (branchCond.cc == Cc.E) branch.taken else branch.fallthrough
            val failure = if (branchCond.cc == Cc.E) branch.fallthrough else branch.taken
            val wake = f.blocks[success] ?: return null
            if (wake.succ != setOf(head.zero) || wake.stmts.any { it is Stmt.Branch }) return null
            val wakeCall = wake.stmts.filterIsInstance<Stmt.Call>().singleOrNull() ?: return null
            if (wakeCall.site.target != unpark || wakeCall.site.handlers.isNotEmpty()) return null
            val waiterValue = wakeCall.site.env[abi.intArg(0)]?.let(::encoded) ?: return null
            if (!field(waiterValue, next.value, waiter)) return null
            val poll = f.blocks[failure] ?: return null
            val pollStore = poll.stmts.filterIsInstance<Stmt.Store>().singleOrNull() ?: return null
            val pollAddress = p.address(pollStore.target) ?: return null
            if (pollStore.width != 4 || !TargetAbi.isThreadEntry(pollAddress.first)) return null
            val subtract = low(pollStore.value) as? Expr.Binary ?: return null
            val old = low(subtract.a) as? Expr.Load ?: return null
            if (subtract.op != BinOp.SUB || subtract.width != 4 || !constant(subtract.b, 1) || old.width != 4 ||
                p.address(old.address) != pollAddress) return null
            val pollBranch = poll.stmts.filterIsInstance<Stmt.Branch>().singleOrNull() ?: return null
            val pollCond = root(pollBranch.cond) as? Expr.Cond ?: return null
            val pollFlags = root(pollCond.flags) as? Expr.Flags ?: return null
            val pollLoad = low(pollFlags.a) as? Expr.Load ?: return null
            if (pollFlags.kind != FlagKind.CMP || pollFlags.operandWidth != 4 || pollLoad.width != 4 ||
                p.address(pollLoad.address) != pollAddress || !constant(pollFlags.b, 1) || pollCond.cc !in setOf(Cc.G, Cc.LE)) return null
            val repeat = if (pollCond.cc == Cc.G) pollBranch.taken else pollBranch.fallthrough
            val slow = if (pollCond.cc == Cc.G) pollBranch.fallthrough else pollBranch.taken
            if (repeat != atomic.start || poll.succ != setOf(repeat, slow) || poll.stmts.lastOrNull() !== pollBranch) return null
            val slowPoll = f.blocks[slow] ?: return null
            if (slowPoll.succ != setOf(atomic.start) || slowPoll.stmts.any { it is Stmt.Branch }) return null
            val slowCall = slowPoll.stmts.filterIsInstance<Stmt.Call>().singleOrNull() ?: return null
            if (slowCall.site.target?.let(safepoint) != true || slowCall.site.handlers.isNotEmpty()) return null
            val blocks = listOf(headBlock, nextBlock, statusBlock, atomic, wake, poll, slowPoll)
            if (blocks.map { it.start }.distinct().size != 7 || head.zero in blocks.map { it.start }) return null
            val ids = blocks.map { it.start }.toSet()
            if (blocks.any { it.start != entry && it.pred.any { pred -> pred !in ids } }) return null
            val expectedCalls = setOf(wakeCall.site, slowCall.site)
            for (b in blocks) for (st in b.stmts) when (st) {
                is Stmt.Store -> if (st !== store && st !== pollStore) return null
                is Stmt.Call -> if (st.site !in expectedCalls) return null
                is Stmt.Return, is Stmt.Terminate, is Stmt.Intrinsic -> return null
                is Stmt.Assign -> {
                    var valid = true
                    st.value.def?.let { def -> SsaBuilder.rewrite(def) { e ->
                        if (e is Expr.Load) {
                            val ok = when (b) {
                                headBlock -> e.width == 4 && p.address(e.address) == p.address(load.address)
                                nextBlock -> field(e, head.value, queue.next)
                                statusBlock, atomic -> field(e, next.value, queue.status)
                                wake -> field(e, next.value, waiter)
                                poll -> e.width == 4 && p.address(e.address) == pollAddress
                                else -> false
                            }
                            if (!ok) valid = false
                        }
                        if (e is Expr.Apply || e is Expr.Binary && e.op in setOf(BinOp.SDIV, BinOp.SREM, BinOp.UDIV, BinOp.UREM)) valid = false
                        null
                    } }
                    if (!valid) return null
                }
                else -> {}
            }
            return Result(entry, headSlot, store, expectedCalls, ids)
        }
    }
}
