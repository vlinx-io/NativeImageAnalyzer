package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class HeapAffineValuesTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private fun value(id: Int) = SsaValue(id, Loc.Reg("rax"), 8, 0, 0)
    @Test fun deepCopiesAndSingleInputJoinsKeepAllocationHub() {
        var e: Expr = Expr.Binary(BinOp.ADD, heap, Expr.Const(2124056, 8), 8)
        repeat(10000) { i ->
            val v = value(i)
            if (i % 3 == 0) v.phiInputs = linkedMapOf(0L to e) else v.def = e
            e = Expr.Use(v)
        }
        val encoded = Expr.Binary(BinOp.SHL, Expr.Binary(BinOp.SUB, e, heap, 8), Expr.Const(2, 8), 8)
        assertEquals(0L to 8496224L, HeapAffineValues.of(encoded))
    }
    @Test fun invariantCycleRequiresAnAnchorAndRejectsChangingBackEdges() {
        val v = value(1); val use = Expr.Use(v)
        v.phiInputs = linkedMapOf(0L to heap, 1L to use)
        assertEquals(1L to 0L, HeapAffineValues.of(use))
        v.phiInputs = linkedMapOf(1L to use)
        assertNull(HeapAffineValues.of(use))
        v.phiInputs = linkedMapOf(0L to heap, 1L to Expr.Binary(BinOp.ADD, use, Expr.Const(8, 8), 8))
        assertNull(HeapAffineValues.of(use))
    }
    @Test fun conflictingOrUnknownInputsRemainUnknown() {
        val v = value(1)
        v.phiInputs = linkedMapOf(0L to heap, 1L to Expr.Const(8, 8))
        assertNull(HeapAffineValues.of(Expr.Use(v)))
        v.phiInputs = linkedMapOf(0L to heap, 1L to Expr.Entry(Loc.Reg("rdi"), 8))
        assertNull(HeapAffineValues.of(Expr.Use(v)))
    }
    @Test fun sharedExpressionDagDoesNotExpandExponentially() {
        var e: Expr = Expr.Const(1, 8)
        repeat(45) { e = Expr.Binary(BinOp.ADD, e, e, 8) }
        assertEquals(0L to (1L shl 45), HeapAffineValues.of(e))
    }

    @Test fun sharedCyclicDiamondsConvergeWithoutPathExpansion() {
        val anchor = value(1)
        var nextId = 2
        var e: Expr = Expr.Use(anchor)
        repeat(32) {
            val left = value(nextId++).apply { phiInputs = linkedMapOf(0L to e, 1L to e) }
            val right = value(nextId++).apply { phiInputs = linkedMapOf(0L to e, 1L to e) }
            val merge = value(nextId++).apply { phiInputs = linkedMapOf(0L to Expr.Use(left), 1L to Expr.Use(right)) }
            e = Expr.Use(merge)
        }
        anchor.phiInputs = linkedMapOf(0L to heap, 1L to e)
        assertEquals(1L to 0L, HeapAffineValues.of(e))
        anchor.phiInputs!![0L] = Expr.Entry(Loc.Reg("rdi"), 8)
        assertNull(HeapAffineValues.of(e))
    }

    @Test fun conflictingAnchorsPropagateAcrossTheEntireCycle() {
        val a = value(1); val b = value(2)
        a.phiInputs = linkedMapOf(0L to heap, 1L to Expr.Use(b))
        b.phiInputs = linkedMapOf(0L to Expr.Use(a), 1L to Expr.Binary(BinOp.ADD, heap, Expr.Const(8, 8), 8))
        assertNull(HeapAffineValues.of(Expr.Use(a)))
        assertNull(HeapAffineValues.of(Expr.Use(b)))
    }

    @Test fun unanchoredCyclesCannotProveAConstantEvenWhenCancelled() {
        val a = value(1); val b = value(2)
        a.def = Expr.Use(b); b.def = Expr.Use(a)
        assertNull(HeapAffineValues.of(Expr.Binary(BinOp.SUB, Expr.Use(a), Expr.Use(b), 8)))
    }
}
