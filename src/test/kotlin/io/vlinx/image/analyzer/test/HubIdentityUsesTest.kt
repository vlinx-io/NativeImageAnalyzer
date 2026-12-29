package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class HubIdentityUsesTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private val klass = Expr.Binary(BinOp.ADD, heap, Expr.Const(4096, 8), 8)
    private fun hub(register: String = "rdi"): Expr {
        val word = Expr.Binary(BinOp.SHR, Expr.Load(Expr.Entry(Loc.Reg(register), 8), 4), Expr.Const(5, 4), 4)
        return Expr.Binary(BinOp.ADD, heap, Expr.Binary(BinOp.MUL, Expr.Ext(word, false, 8), Expr.Const(8, 8), 8), 8)
    }
    private fun phi(vararg inputs: Expr) = SsaValue(1, Loc.Reg("rbx"), 8, 1, 1).also {
        it.phiInputs = inputs.mapIndexed { i, e -> i.toLong() to e }.toMap().toMutableMap()
    }
    private fun compare(e: Expr, constant: Expr = klass) = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, e, constant, 8))
    private fun prove(values: List<SsaValue>, observed: Expr, escaped: List<Expr> = emptyList()) =
        HubIdentityUses.prove(values, listOf(observed), escaped) { it == klass }

    @Test fun nullableTypeTestKeepsItsIndividualHubInput() {
        val pointer = hub(); val merged = phi(pointer, heap)
        assertEquals(setOf(pointer), prove(listOf(merged), compare(Expr.Use(merged))))
    }

    @Test fun distinctObjectClassesRemainDistinctPhiInputs() {
        val first = hub(); val second = hub("rsi"); val merged = phi(first, second, heap)
        assertEquals(setOf(first, second), prove(listOf(merged), compare(Expr.Use(merged))))
    }

    @Test fun classResultsCannotEscapeToReturnsCallsOrStores() {
        val pointer = hub(); val merged = phi(pointer, heap); val value = Expr.Use(merged)
        assertTrue(prove(listOf(merged), compare(value), listOf(value)).isEmpty())
        assertTrue(prove(listOf(merged), compare(value), listOf(pointer)).isEmpty())
        val copy = SsaValue(2, Loc.Reg("rsi"), 8, 2, 2).also { it.def = value }
        assertTrue(prove(listOf(merged, copy), compare(value), listOf(Expr.Use(copy))).isEmpty())
    }

    @Test fun numericUsesAndUnprovedClassConstantsStayUnsupported() {
        val pointer = hub(); val merged = phi(pointer, heap); val value = Expr.Use(merged)
        val arithmetic = SsaValue(2, Loc.Reg("rsi"), 8, 2, 2).also {
            it.def = Expr.Binary(BinOp.ADD, value, Expr.Const(8, 8), 8)
        }
        assertTrue(prove(listOf(merged, arithmetic), compare(value)).isEmpty())
        assertTrue(prove(listOf(merged), compare(value, Expr.Const(4096, 8))).isEmpty())
    }

    @Test fun mixedUnknownAndCyclicInputsSupplyNoValueProof() {
        for (input in listOf(Expr.Const(0, 8), Expr.Unknown("opaque", 8))) {
            val merged = phi(hub(), input)
            assertTrue(prove(listOf(merged), compare(Expr.Use(merged))).isEmpty())
        }
        val cycle = phi(hub(), heap); cycle.phiInputs!![2] = Expr.Use(cycle)
        assertTrue(prove(listOf(cycle), compare(Expr.Use(cycle))).isEmpty())
    }
}
