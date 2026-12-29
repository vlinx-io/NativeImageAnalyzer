package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class InlinedMonitorSignalTest {
    private class Fixture(val headSlot: Long = 4, val nextSlot: Long = 8, val statusSlot: Long = 16, val waiterSlot: Long = 12) {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val obj = Expr.Entry(Loc.Reg("rsi"), 8)
        val blocks = (-1L..7L).associateWith { SsaBlock(it, emptyList()) }
        val values = arrayListOf<SsaValue>()
        val layout = MonitorLayout(120, 16, 24, 64)
        val queue = MonitorQueueLayout(nextSlot, statusSlot)
        val flow = NativeValueFlow.create(listOf(NativeValueFlow.Instruction(30, 7, "lock cmpxchg", "dword ptr [r14 + rcx*8 + 16], edx"), NativeValueFlow.Instruction(37, 1, "ret", "")))!!
        fun add(a: Expr, b: Expr) = Expr.Binary(BinOp.ADD, a, b, 8)
        fun plus(a: Expr, n: Long) = add(a, Expr.Const(n, 8))
        fun pointer(a: Expr) = add(heap, Expr.Binary(BinOp.MUL, a, Expr.Const(8, 8), 8))
        fun field(a: Expr, n: Long) = Expr.Load(plus(pointer(a), n), 4)
        fun save(block: Long, e: Expr): Expr.Use {
            val v = SsaValue(values.size, Loc.Reg("rax"), e.width, block, block).also { it.def = e }
            values.add(v); blocks.getValue(block).stmts.add(Stmt.Assign(v)); return Expr.Use(v)
        }
        fun branch(block: Long, cond: Expr.Cond, taken: Long, fallthrough: Long) {
            blocks.getValue(block).stmts.add(Stmt.Branch(block, cond, taken, fallthrough))
            blocks.getValue(block).succ.addAll(listOf(taken, fallthrough))
        }
        fun zero(block: Long, e: Expr, nonzero: Long) = branch(block, Expr.Cond(Cc.E,
            Expr.Flags(FlagKind.CMP, Expr.Trunc(e, 4), Expr.Const(0, 4), 4)), 7, nonzero)
        val hub = pointer(Expr.Ext(Expr.Binary(BinOp.SHR, Expr.Load(obj, 4), Expr.Const(5, 4), 4), false, 8))
        val offset = Expr.Ext(Expr.Load(plus(hub, layout.hubMonitorSlot), 2), true, 8)
        val monitor = save(-1, Expr.Ext(Expr.Load(add(obj, offset), 4), false, 8))
        val head = save(0, Expr.Ext(field(monitor, headSlot), false, 8))
        val next = save(1, Expr.Ext(field(head, nextSlot), false, 8))
        val expected = save(3, Expr.Ext(field(next, statusSlot), false, 8))
        val condition = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Trunc(expected, 4), field(next, statusSlot), 4))
        val store = Stmt.Store(30, field(next, statusSlot).address, Expr.Select(condition,
            Expr.Binary(BinOp.AND, Expr.Trunc(expected, 4), Expr.Const(-2, 4), 4), field(next, statusSlot), 4), 4)
        val waiter = save(4, Expr.Ext(field(next, waiterSlot), false, 8))
        val wake = CallSite(40, 2000, null).also { it.env = mapOf(Loc.Reg("rdi") to pointer(waiter)) }
        val pollAddress = plus(Expr.Entry(Loc.Reg("r15"), 8), 16)
        val slow = CallSite(60, 3000, null)
        init {
            blocks.getValue(-1).succ.add(0)
            zero(0, head, 1); zero(1, next, 2); zero(2, field(next, statusSlot), 3)
            blocks.getValue(3).stmts.add(store); branch(3, condition, 4, 5)
            blocks.getValue(4).stmts.add(Stmt.Call(40, wake)); blocks.getValue(4).succ.add(7)
            blocks.getValue(5).stmts.add(Stmt.Store(50, pollAddress, Expr.Binary(BinOp.SUB, Expr.Load(pollAddress, 4), Expr.Const(1, 4), 4), 4))
            branch(5, Expr.Cond(Cc.G, Expr.Flags(FlagKind.CMP, Expr.Load(pollAddress, 4), Expr.Const(1, 4), 4)), 3, 6)
            blocks.getValue(6).stmts.add(Stmt.Call(60, slow)); blocks.getValue(6).succ.add(3)
            blocks.getValue(7).stmts.add(Stmt.Return(70, emptyMap()))
            rebuild()
        }
        fun rebuild() {
            blocks.values.forEach { it.pred.clear() }
            blocks.values.forEach { b -> b.succ.forEach { blocks.getValue(it).pred.add(b.start) } }
        }
        fun graph() = SsaFunction(-1, blocks, values, emptyList())
        fun prove() = InlinedMonitorSignal.prove(flow, graph(), 0, layout, queue, waiterSlot, 2000) { it == 3000L }
    }
    @Test fun provesNullGuardsAtomicRetryAndTheExactWaiterArgument() {
        for (f in listOf(Fixture(), Fixture(8, 20, 28, 24))) {
            val result = assertNotNull(f.prove())
            assertEquals(f.headSlot, result.headSlot); assertEquals((0L..6L).toSet(), result.blocks)
            assertEquals(setOf(f.wake, f.slow), result.calls); assertSame(f.store, result.store)
        }
    }
    @Test fun wrongAtomicUpdateRetryGuardOrWakeArgumentCannotProveSignalNext() {
        val changes: List<(Fixture) -> Unit> = listOf(
            { f -> val s = f.store.value as Expr.Select; f.blocks.getValue(3).stmts[1] = f.store.copy(value = s.copy(yes = Expr.Binary(BinOp.AND, Expr.Trunc(f.expected, 4), Expr.Const(-3, 4), 4))) },
            { f -> f.blocks.getValue(3).stmts[1] = f.store.copy(width = 8) },
            { f -> f.wake.env = mapOf(Loc.Reg("rdi") to f.obj) },
            { f -> val b = f.blocks.getValue(0); val br = b.stmts.last() as Stmt.Branch; b.stmts[b.stmts.lastIndex] = br.copy(taken = 1, fallthrough = 7) },
            { f -> f.blocks.getValue(6).succ.clear(); f.blocks.getValue(6).succ.add(7) },
            { f -> val b = f.blocks.getValue(3); val br = b.stmts.last() as Stmt.Branch; b.stmts[b.stmts.lastIndex] = br.copy(taken = 5, fallthrough = 4) },
            { f -> f.blocks.getValue(4).stmts.add(Stmt.Store(45, f.obj, Expr.Const(1, 4), 4)) },
            { f -> f.save(1, Expr.Load(f.obj, 4)) },
            { f -> f.blocks.getValue(2).succ.add(7); f.blocks.getValue(4).pred.add(7) }
        )
        for ((index, change) in changes.withIndex()) {
            val f = Fixture(); change(f)
            if (index != changes.lastIndex) f.rebuild()
            val before = f.graph().dump(); assertNull(f.prove(), "negative $index"); assertEquals(before, f.graph().dump())
        }
    }
    @Test fun learnsWaiterStorageOnlyFromTheExternalRuntimeCallArgument() {
        val f = Fixture()
        // Substitute a canonical signalNext entry head for the inline monitor head.
        val headPointer = Expr.Entry(Loc.Reg("rdi"), 8)
        val node = Expr.Ext(Expr.Load(f.plus(headPointer, f.nextSlot), 4), false, 8)
        val waiter = Expr.Ext(f.field(node, f.waiterSlot), false, 8)
        val call = CallSite(1, 2000, null).also { it.env = mapOf(Loc.Reg("rdi") to f.pointer(waiter)) }
        val block = SsaBlock(0, emptyList()).also { it.stmts.add(Stmt.Call(1, call)) }
        val graph = SsaFunction(0, mapOf(0L to block), emptyList(), emptyList())
        assertEquals(f.waiterSlot, InlinedMonitorSignal.waiterSlot(graph, f.queue, 2000))
        assertNull(InlinedMonitorSignal.waiterSlot(graph, MonitorQueueLayout(44, 16), 2000))
        call.env = mapOf(Loc.Reg("rdi") to f.obj)
        assertNull(InlinedMonitorSignal.waiterSlot(graph, f.queue, 2000))
    }
}
