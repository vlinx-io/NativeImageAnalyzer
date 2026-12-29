package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeIntegerParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertFalse

class NativeIntegerParametersTest {
    private fun infer(vararg code: String): Map<String, String>? {
        val flow = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        return NativeIntegerParameters.infer(flow, listOf("rdi", "rsi"))
    }
    @Test fun arithmeticConsumesEntryValuesBeforeRegisterReuse() {
        assertEquals(mapOf("rdi" to "int", "rsi" to "int"),
            infer("imul edi, esi", "mov esi, 0", "mov rdi, qword ptr [rax]", "ret"))
    }
    @Test fun ambiguousWidthsPointersAndCopiesAreNotIntegerProofs() {
        assertNull(infer("imul rdi, rsi", "ret"))
        assertNull(infer("imul edi, esi", "mov eax, dword ptr [rsi]", "ret"))
        assertNull(infer("mov eax, esi", "add edi, eax", "ret"))
        assertNull(infer("imul di, si", "ret"))
    }
    @Test fun everyIncomingPathAndParameterMustHaveEvidence() {
        assertNull(infer("test eax, eax", "je 4", "imul edi, esi", "ret", "mov rax, rsi", "ret"))
        assertNull(infer("mov esi, 0", "imul edi, esi", "ret"))
    }
    @Test fun mixedFloatOrStackArgumentsCannotBecomeAnIntegerOnlySignature() {
        assertFalse(NativeIntegerParameters.supportsLocations(listOf("rdi", "sp_0x8")))
        val flow = NativeValueFlow.create(listOf(
            NativeValueFlow.Instruction(0, 1, "imul", "edi, esi"),
            NativeValueFlow.Instruction(1, 1, "movsd", "xmm1, xmm0"),
            NativeValueFlow.Instruction(2, 1, "ret", "")))!!
        assertNull(NativeIntegerParameters.discover(flow))
    }
}
