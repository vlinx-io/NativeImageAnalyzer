package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeIntegerExtensionTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { n, s ->
        NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun signedWideOperandsNeedSignExtensionOnEveryPath() {
        assertTrue(NativeSignedIntExtension.prove(flow("movsxd rax, edi", "mov rbx, rax", "ret"), 2, "rbx"))
        assertFalse(NativeSignedIntExtension.prove(flow("mov eax, edi", "ret"), 1, "rax"))
        assertFalse(NativeSignedIntExtension.prove(flow("movsxd rax, edi", "mov eax, eax", "ret"), 2, "rax"))
        assertFalse(NativeSignedIntExtension.prove(flow("movsxd rax, edi", "call 100", "ret"), 2, "rax"))
    }

    @Test fun lowWordPreservedDoesNotProveTheUpperWord() {
        val f = flow("movsxd rax, edi", "ret")
        val scalar = NativeScalarFlow(f)
        assertEquals(scalar.value(0, "edi"), scalar.value(1, "eax"))
        assertFalse(NativeZeroExtended32.prove(f, 1, NativeValueFlow.Location.Register("rax")))
        assertTrue(NativeZeroExtended32.prove(flow("mov eax, edi", "ret"), 1, NativeValueFlow.Location.Register("rax")))
    }
}
