package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeDecimalDivision
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeDecimalDivisionTest {
    private fun graph(code: List<String>) = NativeValueFlow.create(code.mapIndexed { n, text ->
        NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!

    @Test
    fun wideDivisionNeedsMatchingHighProductShiftAndOriginalInput() {
        val code = mutableListOf("mov rsi, 123", "movabs r9, 0xa3d70a3d70a3d70b", "mov rax, rsi", "imul r9",
            "add rdx, rsi", "sar rdx, 6", "inc rdx", "imul r10, rdx, 100", "sub r10, rsi", "ret")
        fun prove() = graph(code).let { NativeDecimalDivision.hasWidePairStep(it, it.instructions.keys, 100) }
        assertTrue(prove())
        code[1] = "movabs r9, 0xa3d70a3d70a3d70c"
        assertFalse(prove())
        code[1] = "movabs r9, 0xa3d70a3d70a3d70b"
        code[4] = "add rdx, rcx"
        assertFalse(prove())
        code[4] = "add rdx, rsi"
        code[5] = "shr rdx, 6"
        assertFalse(prove())
    }

    @Test
    fun narrowDivisionRequiresSignedExtensionAndTruncation() {
        val code = mutableListOf("movsxd r9, ecx", "imul r9, r9, 0x51eb851f", "sar r9, 37", "mov r9d, r9d",
            "inc r9d", "imul edx, r9d, 100", "sub edx, ecx", "ret")
        fun prove() = graph(code).let { NativeDecimalDivision.hasNarrowPairStep(it, it.instructions.keys, 100) }
        assertTrue(prove())
        code[0] = "mov r9d, ecx"
        assertFalse(prove())
        code[0] = "movsxd r9, ecx"
        code[3] = "mov r9, r9"
        assertFalse(prove())
        code[3] = "mov r9d, r9d"
        code[1] = "imul r9, r9, 0x51eb8520"
        assertFalse(prove())
    }
}
