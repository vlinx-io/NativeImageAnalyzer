package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class RegionExceptionsTest {
    private val first = CallSite(10, 100, null)
    private val second = CallSite(20, 200, null)
    private fun value(id: Int) = SsaValue(id, Loc.Reg("rax"), 8, id.toLong(), id.toLong())

    @Test fun sharedHandlerReceivesCaughtObjectsThroughTrampolinePhis() {
        val a = value(1).also { it.phiInputs = mutableMapOf(10L to Expr.Caught(first)) }
        val b = value(2).also { it.def = Expr.Use(a) }
        val joined = value(3).also { it.phiInputs = mutableMapOf(11L to Expr.Use(b), 20L to Expr.Caught(second)) }
        assertTrue(RegionExceptions.caught(Expr.Use(joined), setOf(a, b, joined), setOf(first, second)) { false })
        assertFalse(RegionExceptions.caught(Expr.Use(joined), setOf(a, b, joined), setOf(first)) { false })
    }

    @Test fun ordinaryReturnValuesCannotTurnAnExitIntoAnExceptionHandler() {
        val result = Expr.CallResult(first, Loc.Reg("rax"), 8)
        assertFalse(RegionExceptions.caught(result, emptySet(), setOf(first)) { false })
        assertTrue(RegionExceptions.caught(result, emptySet(), setOf(first)) { it === first })
        assertFalse(RegionExceptions.caught(result.copy(loc = Loc.Reg("xmm0")), emptySet(), setOf(first)) { true })
        assertFalse(RegionExceptions.caught(result, emptySet(), setOf(second)) { true })
    }

    @Test fun mixedNormalValuesAndExternalExceptionsRemainRejected() {
        val joined = value(1).also { it.phiInputs = mutableMapOf(10L to Expr.Caught(first), 20L to Expr.Const(0, 8)) }
        assertFalse(RegionExceptions.caught(Expr.Use(joined), setOf(joined), setOf(first)) { false })
        joined.phiInputs!![20] = Expr.Caught(second)
        assertFalse(RegionExceptions.caught(Expr.Use(joined), setOf(joined), setOf(first)) { false })
        assertFalse(RegionExceptions.caught(Expr.Use(joined), emptySet(), setOf(first, second)) { false })
    }

    @Test fun cyclicOrTransformedValuesDoNotProveExceptions() {
        val a = value(1); val b = value(2)
        a.def = Expr.Use(b); b.def = Expr.Use(a)
        assertFalse(RegionExceptions.caught(Expr.Use(a), setOf(a, b), setOf(first)) { false })
        assertFalse(RegionExceptions.caught(Expr.Trunc(Expr.Caught(first), 4), emptySet(), setOf(first)) { false })
    }
}
