package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class CompressedAddressesTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private val value = Expr.Entry(Loc.Reg("rcx"), 8)
    private fun add(a: Expr, b: Expr) = Expr.Binary(BinOp.ADD, a, b, 8)
    private fun scale(a: Expr, n: Long = 8) = Expr.Binary(BinOp.MUL, a, Expr.Const(n, 8), 8)
    private fun offset(e: Expr) = CompressedAddresses.offset(e) { it == value }

    @Test fun nestedHeapPlusFieldPlusCompressedPhiIsOneReferenceAddress() {
        assertEquals(4L, offset(add(add(heap, Expr.Const(4, 8)), scale(value))))
        assertEquals(12L, offset(add(scale(value), add(Expr.Const(4, 8), add(heap, Expr.Const(8, 8))))))
    }

    @Test fun integerIndexIsNotAnAdditionalReference() {
        val index = Expr.Entry(Loc.Reg("rdx"), 8)
        assertNull(offset(add(add(heap, scale(value)), scale(index))))
        assertNull(offset(add(heap, scale(index))))
    }

    @Test fun absentOrDuplicateHeapAndReferenceAreRejected() {
        assertNull(offset(scale(value)))
        assertNull(offset(add(heap, Expr.Const(4, 8))))
        assertNull(offset(add(add(heap, heap), scale(value))))
        assertNull(offset(add(heap, add(scale(value), scale(value)))))
    }

    @Test fun scaleAndWidthMustMatchTheBinaryEncoding() {
        assertNull(offset(add(heap, scale(value, 4))))
        assertNull(offset(Expr.Binary(BinOp.ADD, heap, scale(value), 4)))
        assertNull(offset(add(add(heap, scale(value)), Expr.Const(4, 4))))
    }

    @Test fun multiplicationOperandOrderDoesNotChangeTheAddress() {
        assertEquals(0L, offset(add(heap, Expr.Binary(BinOp.MUL, Expr.Const(8, 8), value, 8))))
    }
}
