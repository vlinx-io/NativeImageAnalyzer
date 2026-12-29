package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ObjectIdentityTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private fun copy(id: Int, e: Expr) = SsaValue(id, Loc.Slot(id.toLong() * 8), e.width, 0, id.toLong())
        .also { it.def = e }.let(Expr::Use)
    private fun decoded(e: Expr, scale: Long = 8) = Expr.Binary(BinOp.ADD, heap,
        Expr.Binary(BinOp.MUL, e, Expr.Const(scale, 8), 8), 8)

    @Test fun compressedReceiverSurvivesSeparateNarrowAndDecodedSpills() {
        val reference = copy(1, Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4), false, 8))
        val narrow = copy(2, Expr.Trunc(reference, 4))
        val reloaded = copy(3, Expr.Ext(narrow, false, 8))
        val fullAddress = copy(4, decoded(reference))
        assertTrue(ObjectIdentity.same(decoded(reloaded), fullAddress))
    }

    @Test fun unanimousPhiCopiesRetainTheSameReceiver() {
        val reference = copy(1, Expr.Ext(Expr.Entry(Loc.Reg("rcx"), 4), false, 8))
        val phi = SsaValue(3, Loc.Reg("rax"), 8, 1, 1).also {
            it.phiInputs = linkedMapOf(0L to reference, 2L to copy(2, reference))
        }
        assertTrue(ObjectIdentity.same(decoded(Expr.Use(phi)), decoded(reference)))
    }

    @Test fun lossyTruncationAndSignExtensionCannotProveEquality() {
        val wide = Expr.Entry(Loc.Reg("rcx"), 8)
        val narrow = Expr.Trunc(wide, 4)
        assertFalse(ObjectIdentity.same(decoded(Expr.Ext(narrow, false, 8)), decoded(wide)))
        assertFalse(ObjectIdentity.same(decoded(Expr.Ext(narrow, true, 8)), decoded(Expr.Ext(narrow, false, 8))))
        val compressed = Expr.Entry(Loc.Reg("rdx"), 4)
        assertFalse(ObjectIdentity.same(decoded(Expr.Ext(Expr.Trunc(compressed, 2), false, 8)),
            decoded(Expr.Ext(compressed, false, 8))))
    }

    @Test fun differentReferencesAndDifferentScalesStayDistinct() {
        val a = Expr.Ext(Expr.Entry(Loc.Reg("rcx"), 4), false, 8)
        val b = Expr.Ext(Expr.Entry(Loc.Reg("rdx"), 4), false, 8)
        assertFalse(ObjectIdentity.same(decoded(a), decoded(b)))
        assertFalse(ObjectIdentity.same(decoded(a, 4), decoded(a)))
        assertFalse(ObjectIdentity.same(Expr.Binary(BinOp.ADD, decoded(a), Expr.Const(8, 8), 8), decoded(a)))
    }

    @Test fun conflictingAndCyclicPhiOriginsRemainUnproven() {
        val a = SsaValue(1, Loc.Reg("rcx"), 8, 1, 1)
        val b = SsaValue(2, Loc.Reg("rdx"), 8, 2, 2)
        a.phiInputs = linkedMapOf(0L to Expr.Const(7, 8), 2L to Expr.Use(b))
        b.phiInputs = linkedMapOf(0L to Expr.Const(9, 8), 1L to Expr.Use(a))
        assertFalse(ObjectIdentity.same(decoded(Expr.Use(a)), decoded(Expr.Use(b))))
        assertFalse(ObjectIdentity.same(decoded(Expr.Use(a)), decoded(Expr.Const(7, 8))))
    }
}
