package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class FloatingReturnsTest {
    @Test fun tailRecursiveFloatingReturnsKeepScalarParameterWidth() {
        val call = Expr.CallResult(CallSite(10, 1, null), Loc.Reg("xmm0"), 16)
        val entry = Expr.Entry(Loc.Reg("xmm0"), 16)
        for (width in listOf(4, 8)) assertEquals(width, FloatingReturns.forwardedWidth(1,
            { listOf(entry, call) }, { _, _ -> width }))
        assertNull(FloatingReturns.forwardedWidth(1, { listOf(entry, call) }, { _, _ -> null }))
        assertNull(FloatingReturns.forwardedWidth(1, { listOf(call) }, { _, _ -> 8 }))
    }

    @Test fun mutuallyForwardedFloatingReturnsRejectMixedWidthsAndUnknownTargets() {
        val graph = mapOf(1L to listOf(Expr.Entry(Loc.Reg("xmm0"), 16),
            Expr.CallResult(CallSite(10, 2, null), Loc.Reg("xmm0"), 16)),
            2L to listOf(Expr.Insert(Expr.Const(0, 16), Expr.Const(0, 4), 16)))
        assertEquals(4, FloatingReturns.forwardedWidth(1, graph::get, { _, _ -> 4 }))
        assertNull(FloatingReturns.forwardedWidth(1, graph::get, { _, _ -> 8 }))
        assertNull(FloatingReturns.forwardedWidth(1, { graph[it].takeIf { it != graph[2L] } }, { _, _ -> 4 }))
    }

    private fun returnedXmm(vararg code: String): Expr {
        val flow = NativeValueFlow.create(code.mapIndexed { n, text -> NativeValueFlow.Instruction(
            n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        return SsaBuilder(flow).build().blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>()
            .single().env.getValue(Loc.Reg("xmm0"))
    }

    @Test fun loopAccumulatorHasScalarWidthDespiteIntegerReturnResidue() {
        for ((op, width) in listOf("ss" to 4, "sd" to 8)) {
            val value = returnedXmm("xorps xmm0, xmm0", "mov ecx, 3", "add$op xmm0, xmm1", "dec ecx", "jne 2", "mov eax, 7", "ret")
            assertEquals(width, FloatingReturns.width(value))
        }
        assertNull(FloatingReturns.width(returnedXmm("ret")))
        assertNull(FloatingReturns.width(returnedXmm("xorps xmm0, xmm0", "ret")))
        assertNull(FloatingReturns.width(returnedXmm("call 100", "ret")))
    }

    @Test fun conflictingPhiWidthsAreNotGuessed() {
        val value = returnedXmm("test edi, edi", "je 4", "addss xmm0, xmm1", "jmp 5", "addsd xmm0, xmm1", "ret")
        assertNull(FloatingReturns.width(value))
    }

    @Test fun callerEvidenceRequiresUnconvertedXmmResult() {
        val call = CallSite(10, 100, null)
        val result = Expr.CallResult(call, Loc.Reg("xmm0"), 16)
        val copy = SsaValue(1, Loc.Reg("xmm1"), 16, 0, 11).also { it.def = result }
        assertEquals(setOf(call), FloatingReturns.sources(Expr.Trunc(Expr.Use(copy), 4), 4))
        assertNull(FloatingReturns.sources(Expr.Trunc(Expr.Use(copy), 4), 8))
        assertNull(FloatingReturns.sources(Expr.CallResult(call, Loc.Reg("rax"), 8), 4))
        assertNull(FloatingReturns.sources(Expr.Float("f2f", listOf(result), 8), 8))
        assertNull(FloatingReturns.sources(Expr.Const(0, 16), 4))
    }

    @Test fun copiesThroughCyclicPhiNeedRealCallAnchors() {
        val call = CallSite(10, 100, null)
        val p = SsaValue(1, Loc.Reg("xmm0"), 16, 0, 0)
        p.phiInputs = linkedMapOf(1L to Expr.Use(p))
        assertNull(FloatingReturns.sources(Expr.Use(p), 4))
        p.phiInputs!![2L] = Expr.CallResult(call, Loc.Reg("xmm0"), 16)
        assertEquals(setOf(call), FloatingReturns.sources(Expr.Use(p), 4))
    }
}
