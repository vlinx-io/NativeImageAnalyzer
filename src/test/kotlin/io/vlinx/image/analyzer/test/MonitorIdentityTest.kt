package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class MonitorIdentityTest {
    private fun value(id: Int, e: Expr) = SsaValue(id, Loc.Reg("rax"), e.width, 0, id.toLong()).also { it.def = e }
    private fun copy(id: Int, e: Expr): Expr = Expr.Use(value(id, e))
    @Test fun separatelyLoadedFieldsAreDifferentSnapshots() {
        val address = Expr.Entry(Loc.Reg("rdi"), 8)
        val first = copy(1, Expr.Load(address, 8))
        val second = copy(2, Expr.Load(address, 8))
        assertFalse(MonitorIdentity.same(first, second))
        assertTrue(MonitorIdentity.same(first, copy(3, first)))
        assertFalse(MonitorIdentity.same(Expr.Load(address, 8), Expr.Load(address, 8)))
    }
    @Test fun copiesAndUnanimousPhisKeepTheAcquiredValue() {
        val snapshot = copy(1, Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4), false, 8))
        val phi = SsaValue(4, Loc.Reg("rdx"), 8, 1, 4).also {
            it.phiInputs = linkedMapOf(0L to snapshot, 2L to copy(3, snapshot))
        }
        assertTrue(MonitorIdentity.same(snapshot, Expr.Use(phi)))
        phi.phiInputs!![2L] = copy(5, Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4), false, 8))
        assertFalse(MonitorIdentity.same(snapshot, Expr.Use(phi)))
    }
    @Test fun independentCallResultsAndNarrowedCopiesStayDistinct() {
        val first = Expr.CallResult(CallSite(1, 100, null), Loc.Reg("rax"), 8)
        val second = Expr.CallResult(CallSite(2, 100, null), Loc.Reg("rax"), 8)
        assertTrue(MonitorIdentity.same(first, copy(3, first)))
        assertFalse(MonitorIdentity.same(first, second))
        assertFalse(MonitorIdentity.same(copy(4, Expr.Trunc(first, 4)), first))
        assertFalse(MonitorIdentity.same(copy(5, Expr.Ext(Expr.Trunc(first, 4), false, 8)), first))
    }
    @Test fun cyclicAndConflictingPhiInputsCannotProveIdentity() {
        val a = SsaValue(1, Loc.Reg("rax"), 8, 1, 1)
        val b = SsaValue(2, Loc.Reg("rdx"), 8, 2, 2)
        a.phiInputs = linkedMapOf(0L to Expr.Entry(Loc.Reg("rdi"), 8), 2L to Expr.Use(b))
        b.phiInputs = linkedMapOf(0L to Expr.Entry(Loc.Reg("rsi"), 8), 1L to Expr.Use(a))
        assertFalse(MonitorIdentity.same(Expr.Use(a), Expr.Use(b)))
        assertFalse(MonitorIdentity.same(Expr.Use(a), Expr.Use(a)))
    }
}
