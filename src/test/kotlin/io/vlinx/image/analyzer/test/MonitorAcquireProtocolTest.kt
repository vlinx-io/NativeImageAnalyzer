package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class MonitorAcquireProtocolTest {
    private class Fixture {
        val obj = Expr.Entry(Loc.Reg("rdi"), 8)
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val blocks = listOf(0L, 1L, 2L, 3L, 6L, 7L, 8L).associateWith { SsaBlock(it, emptyList()) }
        val values = arrayListOf<SsaValue>()
        val profile = RuntimeMonitorProfile(MonitorLayout(120, 16, 24, 64), 1000, 1001, 1002, 1, 4, 1003, MonitorQueueLayout(8, 16))
        val flow = NativeValueFlow.create(listOf(NativeValueFlow.Instruction(5, 7, "lock cmpxchg", "qword ptr [r14 + rdi*8 + 16], rdx"), NativeValueFlow.Instruction(12, 1, "ret", "")))!!
        fun add(a: Expr, b: Expr) = Expr.Binary(BinOp.ADD, a, b, 8)
        fun save(block: Long, e: Expr): Expr.Use {
            val v = SsaValue(values.size, Loc.Reg("rax"), e.width, block, block).also { it.def = e }
            values.add(v); blocks.getValue(block).stmts.add(Stmt.Assign(v)); return Expr.Use(v)
        }
        fun branch(block: Long, cond: Expr.Cond, equal: Long, other: Long) {
            blocks.getValue(block).stmts.add(Stmt.Branch(block, cond, equal, other))
            blocks.getValue(block).succ.addAll(listOf(equal, other))
        }
        val monitor = save(0, Expr.Ext(Expr.Load(add(obj, Expr.Const(8, 8)), 4), false, 8))
        val token = save(1, Expr.Load(add(Expr.Entry(Loc.Reg("r15"), 8), Expr.Const(64, 8)), 8))
        val ownerAddress = add(add(heap, Expr.Binary(BinOp.MUL, monitor, Expr.Const(8, 8), 8)), Expr.Const(16, 8))
        val owner = save(2, Expr.Load(ownerAddress, 8))
        val compare = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Const(0, 8), Expr.Load(ownerAddress, 8), 8))
        val cas = Stmt.Store(5, ownerAddress, Expr.Select(compare, token, Expr.Load(ownerAddress, 8), 8), 8)
        val site = CallSite(7, profile.enter, null).also { it.env = mapOf(Loc.Reg("rdi") to obj) }
        val calls = hashMapOf(site to CorePipeline.ResolvedCall(CoreSignature("java.lang.Object", "<monitor-enter>", listOf("java.lang.Object"), "void", true, true), listOf(obj), site, null, "monitor-enter"))
        init {
            branch(0, Expr.Cond(Cc.E, Expr.Flags(FlagKind.TEST, Expr.Trunc(monitor, 4), Expr.Trunc(monitor, 4), 4)), 7, 1)
            blocks.getValue(1).succ.add(2)
            branch(2, Expr.Cond(Cc.E, Expr.Flags(FlagKind.TEST, owner, owner, 8)), 3, 6)
            blocks.getValue(3).stmts.add(cas); branch(3, compare, 8, 7)
            blocks.getValue(6).succ.add(7)
            blocks.getValue(7).stmts.add(Stmt.Call(7, site)); blocks.getValue(7).succ.add(8)
            blocks.getValue(8).stmts.add(Stmt.Return(8, emptyMap()))
            rebuild()
        }
        fun rebuild() {
            blocks.values.forEach { it.pred.clear() }
            blocks.values.forEach { b -> b.succ.forEach { blocks.getValue(it).pred.add(b.start) } }
            TailMerge({ false }, { null }, { null }).computeDominators(0, blocks)
        }
        fun graph() = SsaFunction(0, blocks, values, emptyList())
        fun collapse(g: SsaFunction = graph()) = MonitorFastPaths(flow, calls).collapse(g, profile) { 8 }
    }
    @Test fun everyPathMustAcquireExactlyOnce() {
        val f = Fixture(); val result = f.collapse()
        assertEquals(setOf(0L, 8L), result.blocks.keys)
        assertEquals(listOf(f.obj), f.calls.values.single().args)
        assertEquals("monitor-enter", f.calls.values.single().delegation)
    }
    @Test fun wrongOwnerTokenAndEscapesAreRejectedWithoutMutation() {
        val changes: List<(Fixture) -> Unit> = listOf(
            { f -> f.blocks.getValue(3).stmts[0] = f.cas.copy(width = 4) },
            { f -> f.token.value.def = Expr.Load(f.add(Expr.Entry(Loc.Reg("r15"), 8), Expr.Const(72, 8)), 8) },
            { f -> val b = f.blocks.getValue(3); val br = b.stmts.last() as Stmt.Branch; b.stmts[b.stmts.lastIndex] = br.copy(taken = 7, fallthrough = 8) },
            { f -> f.blocks.getValue(6).succ.clear(); f.blocks.getValue(6).succ.add(8) },
            { f -> f.blocks.getValue(7).stmts.add(Stmt.Call(70, f.site)) },
            { f -> f.blocks.getValue(1).stmts.add(Stmt.Store(10, f.obj, Expr.Const(1, 4), 4)) }
        )
        for ((i, change) in changes.withIndex()) {
            val f = Fixture(); change(f); f.rebuild(); val g = f.graph(); val before = g.dump()
            assertSame(g, f.collapse(g), "negative $i"); assertEquals(before, g.dump())
        }
    }
}
