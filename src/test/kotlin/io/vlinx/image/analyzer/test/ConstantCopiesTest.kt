package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstantCopiesTest {
    private fun copy(id: Int, e: Expr) = Expr.Use(SsaValue(id, Loc.Slot(id * 8L), e.width, 1, id.toLong()).apply { def = e })

    @Test fun zeroedVectorSpilledAsScalarKeepsNeutralBits() {
        val zero = copy(1, Expr.Const(0, 16))
        assertEquals(Expr.Const(0, 4), ConstantCopies.resolve(copy(2, Expr.Trunc(zero, 4))))
        assertEquals(Expr.Const(0, 8), ConstantCopies.resolve(copy(3, Expr.Trunc(zero, 8))))
    }

    @Test fun nonzeroFloatBitsAndNarrowingAreExact() {
        assertEquals(Expr.Const(0x3f800000, 4), ConstantCopies.resolve(copy(1, Expr.Trunc(copy(2, Expr.Const(0x123456783f800000, 8)), 4))))
        assertEquals(Expr.Const(Int.MIN_VALUE.toLong(), 4), ConstantCopies.resolve(Expr.Trunc(Expr.Const(0x80000000, 8), 4)))
        assertEquals(Expr.Const(0, 4), ConstantCopies.resolve(Expr.Trunc(Expr.Const(0x100000000, 8), 4)))
    }

    @Test fun signedAndUnsignedExtensionsRetainDifferentHighBits() {
        val low = copy(1, Expr.Const(-1, 4))
        assertEquals(Expr.Const(-1, 8), ConstantCopies.resolve(Expr.Ext(low, true, 8)))
        assertEquals(Expr.Const(0xffffffffL, 8), ConstantCopies.resolve(Expr.Ext(low, false, 8)))
        assertEquals(Expr.Const(-1, 8), ConstantCopies.resolve(copy(2, Expr.Const(-1, 8))))
        assertEquals(Expr.Const(255, 4), ConstantCopies.resolve(Expr.Ext(Expr.Const(-1, 1), false, 4)))
    }

    @Test fun cyclesAndPhiDoNotInventConstants() {
        val v = SsaValue(1, Loc.Reg("rax"), 8, 1, 1)
        v.def = Expr.Use(v)
        assertNull(ConstantCopies.resolve(Expr.Use(v)))
        v.def = null; v.phiInputs = mutableMapOf(0L to Expr.Const(0, 8), 1L to Expr.Const(1, 8))
        assertNull(ConstantCopies.resolve(Expr.Use(v)))
    }

    @Test fun runtimeValuesAndConversionsAreNotCopies() {
        val known = copy(7, Expr.Const(4096, 4))
        assertNull(ConstantCopies.resolve(Expr.Trunc(known, 4)) { it === known.value })
        val input = Expr.Entry(Loc.Reg("rdi"), 8)
        assertNull(ConstantCopies.resolve(Expr.Trunc(input, 4)))
        assertNull(ConstantCopies.resolve(Expr.Load(Expr.Const(4096, 8), 4)))
        assertNull(ConstantCopies.resolve(Expr.Binary(BinOp.XOR, input, input, 8)))
        assertNull(ConstantCopies.resolve(Expr.Float("i2f", listOf(Expr.Const(1, 4)), 4)))
    }
}
