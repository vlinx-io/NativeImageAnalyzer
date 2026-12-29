package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class SsaCheckpointTest {
    @Test fun failedSplitRestoresDefinitionsEdgesAndCallIdentity() {
        val call = CallSite(1, 999, null).also { it.env = mapOf(Loc.Reg("rdi") to Expr.Const(4, 8)) }
        val value = SsaValue(1, Loc.Reg("rax"), 8, 0, 2).also { it.def = Expr.Const(3, 8) }
        val phi = SsaValue(2, Loc.Reg("rax"), 8, 4, 4).also { it.phiInputs = linkedMapOf(0L to Expr.Use(value)) }
        val a = SsaBlock(0, listOf(0, 1, 2, 3)).also { it.stmts.addAll(listOf(Stmt.Call(1, call), Stmt.Assign(value))); it.succ.add(4) }
        val b = SsaBlock(4, listOf(4)).also { it.phis.add(phi); it.pred.add(0); it.idom = 0; it.stmts.add(Stmt.Return(4, emptyMap())) }
        val f = SsaFunction(0, linkedMapOf(0L to a, 4L to b), listOf(value, phi), emptyList())
        val before = f.dump(); val snapshot = SsaCheckpoint(f)
        assertNotNull(TailMerge({false}, {null}, {null}).splitAfter(f, 0, 0))
        call.env = emptyMap(); call.handlers = setOf(4); value.def = Expr.Const(6, 8)
        snapshot.restore()
        assertEquals(before, f.dump()); assertEquals(0, value.block)
        assertEquals(Expr.Const(4, 8), call.env[Loc.Reg("rdi")]); assertTrue(call.handlers.isEmpty())
        assertSame(call, (a.stmts.first() as Stmt.Call).site)
    }
    @Test fun pruningAnAllocationFastPathChangesTheDominatingDefinition() {
        val start = SsaBlock(0, emptyList()).also { it.succ.add(10) }
        val allocation = SsaBlock(10, emptyList()).also { it.pred.add(0); it.succ.add(20); it.idom = 0 }
        val join = SsaBlock(20, emptyList()).also { it.pred.add(10); it.idom = 0 }
        val blocks = listOf(start, allocation, join).associateBy { it.start }
        val f = SsaFunction(0, blocks, emptyList(), emptyList())
        assertFalse(CharPrintProof.dominates(f, 10, 20))
        TailMerge({false}, {null}, {null}).computeDominators(0, blocks)
        assertTrue(CharPrintProof.dominates(f, 10, 20))
    }
}
