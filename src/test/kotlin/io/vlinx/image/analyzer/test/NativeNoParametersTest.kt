package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeNoParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeNoParametersTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun unusedCallsDoNotKillPotentiallyPreservedInputs() {
        assertFalse(NativeNoParameters.unused(graph("call 100", "mov eax, edi", "ret"), "rdi") { _, _ -> true })
        assertTrue(NativeNoParameters.unused(graph("call 100", "mov edi, 7", "mov eax, edi", "ret"), "rdi") { _, _ -> true })
        assertFalse(NativeNoParameters.unused(graph("call 100", "mov edi, 7", "ret"), "rdi") { _, _ -> false })
    }

    @Test fun partialWritesAndAddressUsesConsumeTheInput() {
        for (code in listOf("mov di, 0", "xor di, di", "mov eax, dword ptr [rdi]", "mov qword ptr [rsp + 8], rdi")) {
            assertFalse(NativeNoParameters.unused(graph(code, "ret"), "rdi") { _, _ -> true }, code)
        }
        assertTrue(NativeNoParameters.unused(graph("xor edi, edi", "ret"), "rdi") { _, _ -> false })
    }

    @Test fun everyBranchAndExternalTailMustBeCovered() {
        assertFalse(NativeNoParameters.unused(graph("test eax, eax", "je 4", "mov edi, 0", "ret", "mov eax, edi", "ret"), "rdi") { _, _ -> true })
        assertFalse(NativeNoParameters.unused(graph("jmp 100"), "rdi") { _, _ -> false })
        assertTrue(NativeNoParameters.unused(graph("jmp 100"), "rdi") { _, _ -> true })
    }

    @Test fun vectorZeroingIsAFullOverwriteButCopiesReadTheSource() {
        for (opcode in listOf("pxor", "xorps", "xorpd")) {
            assertTrue(NativeNoParameters.unused(graph("$opcode xmm1, xmm1", "movaps xmm0, xmm1", "ret"), "xmm1") { _, _ -> false })
        }
        assertFalse(NativeNoParameters.unused(graph("movaps xmm0, xmm1", "ret"), "xmm1") { _, _ -> true })
    }
}
