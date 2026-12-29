package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class HeapDerivedValuesTest {
    @Test fun nullableCompressedReferenceSurvivesFourByteSpillAndReload() {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val reference = Expr.Entry(Loc.Reg("rdx"), 8)
        val compressed = Expr.Trunc(Expr.Binary(BinOp.SHR,
            Expr.Binary(BinOp.SUB, reference, heap, 8), Expr.Const(3, 8), 8), 4)
        val phi = SsaValue(41, Loc.Reg("rcx"), 4, 3, 3).apply {
            phiInputs = linkedMapOf(1L to compressed, 2L to Expr.Const(0, 4))
        }
        val storedWord = Expr.Trunc(Expr.Ext(Expr.Use(phi), false, 8), 4)
        assertTrue(HeapDerivedValues.contains(storedWord))
        // The contents of a real integer field are not the pointer used to load it.
        phi.phiInputs!![1L] = Expr.Load(Expr.Binary(BinOp.ADD, heap, Expr.Const(16, 8), 8), 4)
        assertFalse(HeapDerivedValues.contains(storedWord))
    }

    @Test fun memoryContentsDoNotInheritAddressArithmetic() {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val address = Expr.Binary(BinOp.ADD, heap, Expr.Const(16, 8), 8)
        val contents = Expr.Load(address, 8)
        assertTrue(HeapDerivedValues.contains(address))
        assertFalse(HeapDerivedValues.contains(contents))
        assertFalse(HeapDerivedValues.contains(Expr.Binary(BinOp.SUB, contents, Expr.Const(3, 8), 8)))
        val decoded = Expr.Binary(BinOp.ADD, heap, Expr.Binary(BinOp.MUL, Expr.Ext(Expr.Load(address, 4), false, 8), Expr.Const(8, 8), 8), 8)
        assertTrue(HeapDerivedValues.contains(decoded))
        assertFalse(HeapDerivedValues.contains(Expr.Load(decoded, 8)))
    }

    @Test fun cyclicCopiesAndPhiInputsRetainHeapDependence() {
        val a = SsaValue(1, Loc.Reg("rax"), 8, 10, 10)
        val b = SsaValue(2, Loc.Reg("rbx"), 8, 20, 20)
        a.def = Expr.Use(b)
        b.phiInputs = linkedMapOf(10L to Expr.Use(a), 20L to Expr.Const(7, 8))
        assertFalse(HeapDerivedValues.contains(Expr.Use(a)))
        b.phiInputs!![20L] = Expr.Entry(Loc.Reg("r14"), 8)
        assertTrue(HeapDerivedValues.contains(Expr.Use(a)))
    }
}
