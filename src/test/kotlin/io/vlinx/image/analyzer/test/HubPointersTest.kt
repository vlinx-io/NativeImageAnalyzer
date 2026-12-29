package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class HubPointersTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private val receiver = Expr.Entry(Loc.Reg("rdi"), 8)
    private fun word(loadWidth: Int = 4, op: BinOp = BinOp.SHR) =
        Expr.Binary(op, Expr.Load(receiver, loadWidth), Expr.Const(5, 4), 4)
    private fun decoded(value: Expr = Expr.Ext(word(), false, 8), base: Expr = heap, scale: Long = 8) =
        Expr.Binary(BinOp.ADD, base, Expr.Binary(BinOp.MUL, value, Expr.Const(scale, 8), 8), 8)
    private fun constant(offset: Long = 0x206a78) = Expr.Binary(BinOp.ADD, heap, Expr.Const(offset, 8), 8)
    private fun copied(e: Expr) = Expr.Use(SsaValue(1, Loc.Reg("rax"), e.width, 1, 1).also { it.def = e })
    private fun cmp(a: Expr, b: Expr, width: Int = 8) = Expr.Flags(FlagKind.CMP, a, b, width)

    @Test fun decodedHubEqualityFindsTheReceiverInEitherOperandOrder() {
        val expected = receiver to 0x206a78L
        assertEquals(expected, HubPointers.comparison(cmp(decoded(), constant())))
        assertEquals(expected, HubPointers.comparison(cmp(constant(), decoded())))
    }

    @Test fun registerAndStackCopiesPreserveTheHubEvidence() {
        val w = copied(Expr.Ext(copied(word()), false, 8))
        val pointer = copied(decoded(w))
        assertEquals(receiver to 0x206a78L, HubPointers.comparison(cmp(pointer, copied(constant()))))
        assertEquals(receiver, HubPointers.objectOf(pointer))
    }

    @Test fun commutedAddAndScaleStillDescribeTheSameDecodedPointer() {
        val scaled = Expr.Binary(BinOp.MUL, Expr.Const(8, 8), Expr.Ext(word(), false, 8), 8)
        val value = Expr.Binary(BinOp.ADD, scaled, heap, 8)
        val address = Expr.Binary(BinOp.ADD, Expr.Const(0x206a78, 8), heap, 8)
        assertEquals(receiver to 0x206a78L, HubPointers.comparison(cmp(value, address)))
    }

    @Test fun truncatedPointersAndMixedRepresentationsAreNotExactHubEquality() {
        assertNull(HubPointers.comparison(cmp(decoded(), constant(), 4)))
        assertNull(HubPointers.comparison(cmp(decoded(), Expr.Const(0x40d4f, 8))))
        assertNull(HubPointers.comparison(cmp(Expr.Ext(word(), false, 8), constant())))
        assertNull(HubPointers.comparison(Expr.Flags(FlagKind.TEST, decoded(), constant(), 8)))
    }

    @Test fun wrongBasesScalesAndHeaderOperationsDoNotProveAClass() {
        val cyclic = SsaValue(2, Loc.Reg("rsi"), 8, 1, 2)
        cyclic.def = Expr.Ext(Expr.Use(cyclic), false, 8)
        assertNull(HubPointers.comparison(cmp(decoded(Expr.Use(cyclic)), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(base=receiver), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(scale=4), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(Expr.Ext(word(8), false, 8)), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(Expr.Ext(word(op=BinOp.SAR), false, 8)), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(Expr.Ext(word(), true, 8)), constant())))
        assertNull(HubPointers.comparison(cmp(decoded(Expr.Ext(Expr.Trunc(word(), 2), false, 8)), constant())))
    }

    @Test fun displacedOrNonconstantClassPointersCannotSupplyAnExactHub() {
        val displaced = Expr.Binary(BinOp.ADD, decoded(), Expr.Const(8, 8), 8)
        assertNull(HubPointers.comparison(cmp(displaced, constant())))
        assertNull(HubPointers.comparison(cmp(decoded(), constant(0x206a79))))
        assertNull(HubPointers.comparison(cmp(decoded(), decoded())))
    }

    private fun merged(vararg values: Expr): Expr = Expr.Use(SsaValue(3, Loc.Reg("r9"), 8, 3, 3).also {
        it.phiInputs = values.mapIndexed { index, value -> index.toLong() to value }.toMap().toMutableMap()
    })

    @Test fun equalityExcludesSentinelButDoesNotBecomeAnExactComparison() {
        val phi = merged(decoded(), heap)
        assertNull(HubPointers.comparison(cmp(phi, constant())))
        assertEquals(receiver to 0x206a78L, HubPointers.positiveComparison(cmp(phi, constant())))
        assertEquals(receiver to 0x206a78L, HubPointers.positiveComparison(cmp(constant(), copied(phi))))
        assertNull(HubPointers.positiveComparison(cmp(phi, constant(0))))
        assertNull(HubPointers.positiveComparison(cmp(phi, constant(), 4)))
    }

    @Test fun positiveGuardRequiresEveryNonSentinelArmToNameTheSameObject() {
        assertEquals(receiver to 0x206a78L,
            HubPointers.positiveComparison(cmp(merged(merged(decoded(), heap), decoded()), constant())))
        val other = Expr.Binary(BinOp.ADD, receiver, Expr.Const(8, 8), 8)
        val otherWord = Expr.Binary(BinOp.SHR, Expr.Load(other, 4), Expr.Const(5, 4), 4)
        assertNull(HubPointers.positiveComparison(cmp(merged(decoded(), decoded(Expr.Ext(otherWord, false, 8)), heap), constant())))
        assertNull(HubPointers.positiveComparison(cmp(merged(decoded(), Expr.Const(0, 8)), constant())))
        assertNull(HubPointers.positiveComparison(cmp(merged(heap, heap), constant())))
        assertNull(HubPointers.positiveComparison(cmp(merged(decoded(), Expr.Unknown("unproved", 8)), constant())))
    }

    @Test fun cyclicHubMergesCannotSupplyAnIndependentTypeProof() {
        val cycle = SsaValue(4, Loc.Reg("r9"), 8, 4, 4)
        cycle.phiInputs = linkedMapOf(1L to Expr.Use(cycle), 2L to decoded(), 3L to heap)
        assertNull(HubPointers.positiveComparison(cmp(Expr.Use(cycle), constant())))
    }


    @Test fun positiveGuardRequiresADistinctEqualityEdge() {
        val flags = cmp(merged(decoded(), heap), constant())
        fun branch(cc: Cc, taken: Long = 10, fallthrough: Long = 20) =
            Stmt.Branch(1, Expr.Cond(cc, flags), taken, fallthrough)
        assertEquals(Triple(receiver, 0x206a78L, 10L), HubPointers.positiveGuard(branch(Cc.E)))
        assertEquals(Triple(receiver, 0x206a78L, 20L), HubPointers.positiveGuard(branch(Cc.NE)))
        assertNull(HubPointers.positiveGuard(branch(Cc.E, 10, 10)))
        assertNull(HubPointers.positiveGuard(branch(Cc.NE, 10, 10)))
        assertNull(HubPointers.positiveGuard(branch(Cc.L)))
        var diamond = merged(decoded(), heap)
        repeat(40) { diamond = merged(diamond, diamond, heap) }
        assertEquals(receiver to 0x206a78L, HubPointers.positiveComparison(cmp(diamond, constant())))
    }

}
