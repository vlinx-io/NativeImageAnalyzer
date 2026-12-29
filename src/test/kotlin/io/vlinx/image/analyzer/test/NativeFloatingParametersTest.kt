package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeFloatingParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeFloatingParametersTest {
    private fun infer(vararg code: String) = NativeFloatingParameters.discover(NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!)
    @Test fun scalarSpillsRetainDistinctWidthsAndAbiOrder() {
        assertEquals(mapOf("xmm0" to "float", "xmm1" to "double"), infer("sub rsp, 32",
            "vmovsd qword ptr [rsp + 16], xmm1", "vmovss dword ptr [rsp + 8], xmm0", "call 100", "ret"))
    }
    @Test fun mixedInputsAndAmbiguousBitCopiesRejectTheSignature() {
        assertNull(infer("movss xmm1, xmm0", "test edi, edi", "ret"))
        assertNull(infer("movss xmm1, xmm0", "shl edi, 1", "ret"))
        assertNull(infer("movss xmm1, xmm0", "mov rax, qword ptr [rsp + 16]", "ret"))
        assertNull(infer("movq rax, xmm0", "ret"))
        assertNull(infer("movss xmm1, xmm0", "movsd xmm2, xmm0", "ret"))
    }
    @Test fun destructiveArithmeticReadsBothInputs() {
        assertEquals(mapOf("xmm0" to "double", "xmm1" to "double"), infer("addsd xmm0, xmm1", "ret"))
    }
    @Test fun incomingStackArgumentsMustSurviveInOnePhysicalFrame() {
        assertEquals(mapOf("qword ptr [rsp + 48]" to "double"),
            infer("sub rsp, 32", "movsd xmm0, qword ptr [rsp + 48]", "ret"))
        assertNull(infer("sub rsp, 32", "mov qword ptr [rsp + 48], 0", "movsd xmm0, qword ptr [rsp + 48]", "ret"))
        assertNull(infer("sub rsp, 32", "movsd xmm0, qword ptr [rsp + 48]", "add rsp, 8", "movsd xmm1, qword ptr [rsp + 40]", "ret"))
    }
}
