package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class MonitorFastPathsTest {
    private class Fixture(val objectSlot: Long = 8, val owner: Long = 16, val countSlot: Long = 24,
                          val headSlot: Long = 4, val nextSlot: Long = 8, val statusSlot: Long = 16) {
        val obj = Expr.Entry(Loc.Reg("rdi"), 8)
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val blocks = (0L..9L).associateWith { SsaBlock(it, emptyList()) }.toMutableMap()
        val values = arrayListOf<SsaValue>()
        val profile = RuntimeMonitorProfile(MonitorLayout(120, owner, countSlot, 64), 1000, 1001, 1002, 1, headSlot, 1003, MonitorQueueLayout(nextSlot, statusSlot))
        val flow = NativeValueFlow.create(listOf(NativeValueFlow.Instruction(0, 1, "ret", "")))!!
        fun plus(a: Expr, n: Long) = Expr.Binary(BinOp.ADD, a, Expr.Const(n, 8), 8)
        fun pointer(e: Expr) = Expr.Binary(BinOp.ADD, heap, Expr.Binary(BinOp.MUL, e, Expr.Const(8, 8), 8), 8)
        fun field(e: Expr, n: Long, width: Int = 4) = Expr.Load(plus(pointer(e), n), width)
        fun save(block: Long, expression: Expr): Expr.Use {
            val v = SsaValue(values.size, Loc.Reg("rax"), expression.width, block, block).also { it.def = expression }
            values.add(v); blocks.getValue(block).stmts.add(Stmt.Assign(v)); return Expr.Use(v)
        }
        fun test(block: Long, e: Expr, n: Long, equal: Long, other: Long) {
            blocks.getValue(block).stmts.add(Stmt.Branch(block, Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Trunc(e, 4), Expr.Const(n, 4), 4)), equal, other))
            blocks.getValue(block).succ.addAll(listOf(equal, other))
        }
        val monitor = save(0, Expr.Ext(Expr.Load(plus(obj, objectSlot), 4), false, 8))
        val count = save(1, Expr.Ext(field(monitor, countSlot), false, 8))
        val head = save(5, Expr.Ext(field(monitor, headSlot), false, 8))
        val next = save(6, Expr.Ext(field(head, nextSlot), false, 8))
        val status = save(7, Expr.Ext(field(next, statusSlot), false, 8))
        val partial = CallSite(8, profile.signalExit, null).also { it.env = mapOf(Loc.Reg("rdi") to obj, Loc.Reg("rsi") to Expr.Const(1, 8)) }
        val calls = hashMapOf(partial to CorePipeline.ResolvedCall(CoreSignature("<unresolved>", "partial monitor release", listOf("java.lang.Object", "int"), "void", true, true),
            listOf(obj, Expr.Const(1, 8)), partial, null, "unresolved"))
        init {
            blocks.getValue(0).succ.add(1)
            test(1, count, 1, 2, 3)
            blocks.getValue(2).stmts.add(Stmt.Store(2, plus(pointer(monitor), owner), Expr.Const(0, 8), 8)); blocks.getValue(2).succ.add(4)
            blocks.getValue(3).stmts.add(Stmt.Store(3, plus(pointer(monitor), countSlot), Expr.Binary(BinOp.SUB, Expr.Trunc(count, 4), Expr.Const(1, 4), 4), 4)); blocks.getValue(3).succ.add(4)
            test(4, count, 1, 5, 9); test(5, head, 0, 9, 6); test(6, next, 0, 9, 7); test(7, status, 0, 9, 8)
            blocks.getValue(8).stmts.add(Stmt.Call(8, partial)); blocks.getValue(8).succ.add(9)
            blocks.getValue(9).stmts.add(Stmt.Return(9, emptyMap()))
            rebuild()
        }
        fun rebuild() {
            blocks.values.forEach { it.pred.clear() }
            blocks.values.forEach { b -> b.succ.forEach { blocks.getValue(it).pred.add(b.start) } }
            TailMerge({ false }, { null }, { null }).computeDominators(0, blocks)
        }
        fun graph() = SsaFunction(0, blocks, values, emptyList())
        fun collapse(g: SsaFunction = graph()) = MonitorFastPaths(flow, calls).collapse(g, profile) { objectSlot }
        fun mode(expression: Expr) {
            partial.env = partial.env + (Loc.Reg("rsi") to expression)
            calls[partial] = calls.getValue(partial).copy(args = listOf(obj, expression))
        }
        fun boolMode(value: Expr = status): Expr {
            val flag = Expr.Cond(Cc.NE, Expr.Flags(FlagKind.TEST, Expr.Trunc(value, 4), Expr.Trunc(value, 4), 4))
            return Expr.Ext(Expr.Ext(Expr.Trunc(Expr.Insert(monitor, Expr.BoolToInt(flag, 1), 8), 1), false, 4), false, 8)
        }
    }
    @Test fun completeReleaseAndChangedStorageLayoutsAreProved() {
        for (f in listOf(Fixture(), Fixture(12, 32, 44, 8, 20, 28))) {
            val result = f.collapse()
            assertEquals(setOf(0L, 1L, 9L), result.blocks.keys)
            assertEquals("monitor-exit", f.calls.values.single().delegation)
            assertEquals(listOf(f.obj), f.calls.values.single().args)
        }
        Fixture().also { f -> f.mode(f.boolMode()); assertEquals(setOf(0L, 1L, 9L), f.collapse().blocks.keys) }
    }
    @Test fun incompleteReleaseAndForeignEffectsLeaveTheGraphUnchanged() {
        val changes: List<(Fixture) -> Unit> = listOf(
            { f -> val st = f.blocks.getValue(2).stmts.single() as Stmt.Store; f.blocks.getValue(2).stmts[0] = st.copy(width = 4) },
            { f -> val st = f.blocks.getValue(3).stmts.single() as Stmt.Store; f.blocks.getValue(3).stmts[0] = st.copy(value = Expr.Binary(BinOp.SUB, Expr.Trunc(f.count, 4), Expr.Const(2, 4), 4)) },
            { f -> f.blocks.getValue(2).stmts.add(Stmt.Store(20, f.obj, Expr.Const(7, 4), 4)) },
            { f -> f.mode(Expr.Const(-1, 8)) },
            { f -> f.mode(Expr.Insert(f.monitor, Expr.BoolToInt(Expr.Cond(Cc.NE, Expr.Flags(FlagKind.TEST, Expr.Trunc(f.status, 4), Expr.Trunc(f.status, 4), 4)), 1), 8)) },
            { f -> f.partial.env = f.partial.env + (Loc.Reg("rdi") to Expr.Entry(Loc.Reg("rsi"), 8)) },
            { f -> val fresh = f.save(8, Expr.Ext(f.field(f.next, f.statusSlot), false, 8)); f.mode(f.boolMode(fresh)) },
            { f -> val b = f.blocks.getValue(5); val br = b.stmts.last() as Stmt.Branch; b.stmts[b.stmts.lastIndex] = br.copy(taken = br.fallthrough, fallthrough = br.taken) },
            { f -> f.blocks.getValue(9).stmts[0] = Stmt.Return(9, mapOf(Loc.Reg("rax") to f.count)) },
            { f -> f.save(2, Expr.Load(f.obj, 4)) }
        )
        for ((index, change) in changes.withIndex()) {
            val f = Fixture(); change(f); f.rebuild(); val g = f.graph(); val before = g.dump()
            assertSame(g, f.collapse(g), "negative $index"); assertEquals(before, g.dump(), "negative $index mutation")
            assertEquals("unresolved", f.calls.values.single().delegation)
        }
    }
    private fun copiedExits(f: Fixture): List<SsaValue> {
        val copies = arrayListOf<SsaValue>()
        for ((from, tail) in listOf(4L to 10L, 5L to 11L, 6L to 12L, 7L to 13L, 8L to 14L)) {
            val b = f.blocks.getValue(from)
            b.stmts.replaceAll { st -> if (st is Stmt.Branch) st.copy(taken = if (st.taken == 9L) tail else st.taken,
                fallthrough = if (st.fallthrough == 9L) tail else st.fallthrough) else st }
            b.succ.remove(9); b.succ.add(tail)
            f.blocks[tail] = SsaBlock(tail, emptyList()).also { it.succ.add(9) }
            copies.add(f.save(tail, Expr.Entry(Loc.Reg("r14"), 8)).value)
        }
        val phi = SsaValue(f.values.size, Loc.Reg("rax"), 8, 9, 9).also {
            it.phiInputs = copies.associate { v -> v.block to Expr.Use(v) }.toMutableMap()
        }
        f.values.add(phi); f.blocks.getValue(9).phis.add(phi)
        f.blocks.getValue(9).stmts[0] = Stmt.Return(9, mapOf(Loc.Reg("rax") to Expr.Use(phi)))
        f.rebuild(); return copies
    }
    @Test fun duplicatedReferenceReturnCopiesDoNotSplitOneReleaseProtocol() {
        val f = Fixture(); copiedExits(f)
        val result = f.collapse()
        assertEquals(setOf(0L, 1L, 9L), result.blocks.keys)
        assertEquals(Expr.Entry(Loc.Reg("r14"), 8), result.blocks.getValue(9).phis.single().phiInputs!![1])
    }
    @Test fun differentCapturedReturnsAndReadsAfterTheReleaseAreNotCopies() {
        for (value in listOf<Expr>(Expr.Entry(Loc.Reg("rsi"), 8), Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 8))) {
            val f = Fixture(); copiedExits(f).last().def = value
            val g = f.graph(); val before = g.dump()
            assertSame(g, f.collapse(g)); assertEquals(before, g.dump())
        }
    }

}
