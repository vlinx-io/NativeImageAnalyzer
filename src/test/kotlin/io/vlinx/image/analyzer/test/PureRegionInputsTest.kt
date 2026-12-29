package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class PureRegionInputsTest {
    private fun value(id: Int) = SsaValue(id, Loc.Reg("rax"), 8, id.toLong(), id.toLong())

    @Test fun sharedDiamondsDoNotExpandEveryPath() {
        var id = 1
        var left = value(id++).also { it.def = Expr.Const(17, 8) }
        var right = value(id++).also { it.def = Expr.Const(17, 8) }
        repeat(36) {
            val edges = mutableMapOf(0L to Expr.Use(left), 1L to Expr.Use(right))
            left = value(id++).also { it.phiInputs = edges.toMutableMap() }
            right = value(id++).also { it.phiInputs = edges.toMutableMap() }
        }
        var evaluations = 0
        val inputs = PureRegions.CanonicalInputs {
            assertTrue(++evaluations <= 128, "Shared inputs were repeatedly expanded")
            (it as? Expr.Const)?.value
        }
        assertEquals(PureRegions.Canon.Const(17), inputs.canon(left))
        assertEquals(PureRegions.Canon.Const(17), inputs.canon(right))
        assertEquals(2, evaluations)
    }

    @Test fun conflictingCyclesDoNotCachePartialConstants() {
        val a = value(1); val b = value(2)
        a.phiInputs = mutableMapOf(0L to Expr.Const(11, 8), 2L to Expr.Use(b))
        b.phiInputs = mutableMapOf(0L to Expr.Const(22, 8), 1L to Expr.Use(a))
        for ((first, second) in listOf(a to b, b to a)) {
            val inputs = PureRegions.CanonicalInputs { (it as? Expr.Const)?.value }
            assertEquals(PureRegions.Canon.Leaf(first), inputs.canon(first))
            assertEquals(PureRegions.Canon.Leaf(second), inputs.canon(second))
        }
    }

    @Test fun anchoredCopyCycleRetainsItsConstant() {
        val a = value(1); val b = value(2)
        a.phiInputs = mutableMapOf(0L to Expr.Const(11, 8), 2L to Expr.Use(b))
        b.def = Expr.Use(a)
        val inputs = PureRegions.CanonicalInputs { (it as? Expr.Const)?.value }
        assertEquals(PureRegions.Canon.Const(11), inputs.canon(a))
        assertEquals(PureRegions.Canon.Const(11), inputs.canon(b))
    }

    @Test fun unanchoredCopyCycleDoesNotInventAConstant() {
        val a = value(1); val b = value(2)
        a.def = Expr.Use(b); b.def = Expr.Use(a)
        val inputs = PureRegions.CanonicalInputs { (it as? Expr.Const)?.value }
        assertEquals(PureRegions.Canon.Cycle, inputs.canon(a))
        assertEquals(PureRegions.Canon.Cycle, inputs.canon(b))
    }
}
