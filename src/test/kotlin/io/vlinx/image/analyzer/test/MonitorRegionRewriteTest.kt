package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class MonitorRegionRewriteTest {
    private val obj = Expr.Entry(Loc.Reg("rdi"), 8)
    private fun call(address: Long): CorePipeline.ResolvedCall {
        val site = CallSite(address, 1000, null)
        return CorePipeline.ResolvedCall(CoreSignature("java.lang.Object", "<monitor-exit>", listOf("java.lang.Object"), "void", true, true), listOf(obj), site, null, "monitor-exit")
    }
    private fun value(id: Int, block: Long, def: Expr) = SsaValue(id, Loc.Reg("rax"), def.width, block, block).also { it.def = def }
    private fun graph(copy: Expr, alternate: Expr = copy, narrow: Boolean = false): SsaFunction {
        val entry = SsaBlock(0, listOf(0)); val left = SsaBlock(1, listOf(1)); val right = SsaBlock(2, listOf(2)); val exit = SsaBlock(3, listOf(3))
        val a = value(0, 1, copy); val b = value(1, 2, alternate)
        val phi = SsaValue(2, Loc.Reg("rax"), 8, 3, 3).also { it.phiInputs = linkedMapOf(1L to Expr.Use(a), 2L to Expr.Use(b)) }
        entry.stmts.add(Stmt.Branch(0, Expr.Const(1, 1), 1, 2)); entry.succ.addAll(listOf(1, 2))
        left.stmts.add(Stmt.Assign(a)); left.succ.add(3); left.pred.add(0)
        right.stmts.add(Stmt.Assign(b)); right.succ.add(3); right.pred.add(0)
        exit.pred.addAll(listOf(1, 2)); exit.phis.add(phi)
        exit.stmts.add(Stmt.Return(3, mapOf(Loc.Reg("rax") to if (narrow) Expr.Trunc(Expr.Use(phi), 4) else Expr.Use(phi))))
        return SsaFunction(0, linkedMapOf(0L to entry, 1L to left, 2L to right, 3L to exit), listOf(a, b, phi), emptyList())
    }
    @Test fun preservesCapturedValuesAndKeepsFollowingReadsAfterTheBoundary() {
        val saved = value(9, -1, Expr.Load(obj, 8))
        val g = graph(Expr.Use(saved)); val calls = hashMapOf<CallSite, CorePipeline.ResolvedCall>()
        val r = MonitorRegionRewrite.replace(g, 0, 3, setOf(0, 1, 2), 0, call(0), calls)!!
        assertEquals(setOf(0L, 3L), r.blocks.keys)
        assertEquals(Expr.Use(saved), r.blocks.getValue(3).phis.single().phiInputs!![0])
        assertIs<Stmt.Call>(r.blocks.getValue(0).stmts.single())
        assertEquals(0L, r.blocks.getValue(3).idom)
    }
    @Test fun willNotReevaluateALoadOrInventACommonValue() {
        for (g in listOf(graph(Expr.Load(obj, 8)), graph(Expr.Ext(Expr.Load(obj, 4), false, 8)), graph(Expr.Const(1, 8), Expr.Const(2, 8)))) {
            val before = g.dump(); val calls = hashMapOf<CallSite, CorePipeline.ResolvedCall>()
            assertNull(MonitorRegionRewrite.replace(g, 0, 3, setOf(0, 1, 2), 0, call(0), calls))
            assertEquals(before, g.dump()); assertTrue(calls.isEmpty())
        }
    }
    @Test fun narrowsOnlyWhenEveryConsumerIgnoresTheUpperWord() {
        val param = Expr.Entry(Loc.Reg("rsi"), 8)
        val spilled = Expr.Ext(Expr.Trunc(param, 4), false, 8)
        val wide = graph(param, spilled)
        assertNull(MonitorRegionRewrite.replace(wide, 0, 3, setOf(0, 1, 2), 0, call(0), hashMapOf()))
        val narrow = graph(param, spilled, true)
        val result = MonitorRegionRewrite.replace(narrow, 0, 3, setOf(0, 1, 2), 0, call(0), hashMapOf())!!
        assertEquals(spilled, result.blocks.getValue(3).phis.single().phiInputs!![0])
    }
}
