package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class DwordValuesTest {
    private fun copy(id: Int, expression: Expr): Expr.Use = Expr.Use(
        SsaValue(id, Loc.Slot(id.toLong() * 8), expression.width, 0, id.toLong()).also { it.def = expression })
    private fun load(register: String) = Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg(register), 8), 4), false, 8)
    private fun phi(vararg inputs: Expr): Expr.Use = Expr.Use(
        SsaValue(100, Loc.Reg("rax"), 8, 1, 1).also {
            it.phiInputs = inputs.mapIndexed { i, e -> i.toLong() to e }.toMap(LinkedHashMap())
        })

    @Test fun distinctCompressedLoadsRemainLosslessAcrossMergeAndCopies() {
        val a = copy(1, load("rsi"))
        val b = copy(2, Expr.Ext(Expr.Trunc(copy(3, load("rdi")), 4), false, 8))
        val merged = phi(a, b)
        assertTrue(DwordValues.lossless(merged))
        assertTrue(DwordValues.lossless(copy(4, merged)))
    }

    @Test fun signedAndFullWidthInputsDoNotProveLosslessSpills() {
        val signed = Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4), true, 8)
        assertFalse(DwordValues.lossless(phi(load("rdi"), signed)))
        assertFalse(DwordValues.lossless(phi(load("rdi"), Expr.Entry(Loc.Reg("rdx"), 8))))
        assertFalse(DwordValues.lossless(phi(load("rdi"), Expr.Const(0x100000000L, 8))))
        assertFalse(DwordValues.lossless(Expr.Const(-1, 8)))
    }

    @Test fun unsignedDwordBoundaryFitsButArithmeticNeedsIndependentProof() {
        assertTrue(DwordValues.lossless(phi(Expr.Const(0, 8), Expr.Const(0xffffffffL, 8))))
        assertFalse(DwordValues.lossless(Expr.Binary(BinOp.ADD, load("rdi"), Expr.Const(1, 8), 8)))
    }

    @Test fun recursiveCopiesCannotSupplyTheirOwnWidthProof() {
        val a = SsaValue(1, Loc.Reg("rax"), 8, 1, 1)
        val b = SsaValue(2, Loc.Reg("rdx"), 8, 2, 2)
        a.phiInputs = linkedMapOf(0L to load("rsi"), 2L to Expr.Use(b))
        b.def = Expr.Use(a)
        assertFalse(DwordValues.lossless(Expr.Use(a)))
    }
}
