package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class FloatingLoadsTest {
    private fun loads(vararg code: String): Set<Expr.Load> {
        val flow = NativeValueFlow.create(code.mapIndexed { n, text -> NativeValueFlow.Instruction(
            n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        val ssa = SsaBuilder(flow).build()
        return FloatingLoads.collect(ssa.blocks.values.asSequence().flatMap { it.stmts.asSequence() }
            .filterIsInstance<Stmt.Assign>().mapNotNull { it.value.def })
    }

    @Test fun registerLowLaneAndDirectMemoryOperandsBothProveFloatingLoads() {
        for ((suffix, size, width) in listOf(Triple("ss", "dword", 4), Triple("sd", "qword", 8))) {
            val found = loads("vmov$suffix xmm0, $size ptr [rdi+rcx*$width+8]",
                "vmul$suffix xmm1, xmm0, $size ptr [rdi+rdx*$width+8]", "ret")
            assertEquals(2, found.size)
            assertEquals(setOf(width), found.map { it.width }.toSet())
        }
    }

    @Test fun integerConversionDoesNotTurnIntegerArrayIntoFloatArray() {
        assertTrue(loads("cvtsi2ss xmm0, dword ptr [rdi+rcx*4+8]", "mulss xmm0, xmm1", "ret").isEmpty())
        assertTrue(loads("mov eax, dword ptr [rdi+rcx*4+8]", "cvtsi2sd xmm0, eax", "ret").isEmpty())
    }

    @Test fun floatingComparisonSuppliesEvidenceWithoutArithmetic() {
        assertEquals(1, loads("movss xmm0, dword ptr [rdi+rcx*4+8]", "ucomiss xmm0, xmm1", "ret").size)
    }

    @Test fun conversionsUseSourceWidth() {
        assertEquals(setOf(4), loads("cvtss2sd xmm0, dword ptr [rdi+rcx*4+8]", "ret").map { it.width }.toSet())
        assertEquals(setOf(8), loads("cvttsd2si eax, qword ptr [rdi+rcx*8+8]", "ret").map { it.width }.toSet())
    }

    @Test fun partialLoadsAndBitMasksDoNotProveElementType() {
        val load = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 8)
        assertTrue(FloatingLoads.collect(sequenceOf(Expr.Float("mul", listOf(Expr.Trunc(load, 4)), 4))).isEmpty())
        assertTrue(FloatingLoads.collect(sequenceOf(Expr.Float("xor", listOf(load), 8))).isEmpty())
    }

    @Test fun copiedCyclicPhiKeepsAnchorAndIgnoresOverwrittenLane() {
        val source = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4)
        val overwritten = Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4)
        val p = SsaValue(1, Loc.Reg("xmm0"), 16, 0, 0)
        p.phiInputs = linkedMapOf(1L to Expr.Use(p), 2L to Expr.Insert(overwritten, source, 16))
        assertEquals(setOf(source), FloatingLoads.collect(sequenceOf(
            Expr.Float("mul", listOf(Expr.Trunc(Expr.Use(p), 4)), 4))))
    }
}
