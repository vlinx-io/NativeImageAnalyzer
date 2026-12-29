package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeNullableFieldReadTest {
    @Test fun decodedAndZeroPathsMustReferToTheSameField() {
        fun graph(test: String) = NativeValueFlow.create(listOf("mov ecx, dword ptr [rsi + 16]", test, "je 5",
            "lea rcx, [r14 + rcx*8]", "jmp 6", "mov rcx, r14", "mov rdx, rcx", "call rax").mapIndexed { n, s ->
            NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        }, entryArguments = true)!!
        val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rsi")), NativeValueFlow.Encoding.ADDRESS)
        assertEquals(NativeFieldRead.Read(16,4), NativeNullableFieldRead.reference(graph("test ecx, ecx"),7,"rdx",owner))
        assertNull(NativeNullableFieldRead.reference(graph("test edi, edi"),7,"rdx",owner))
    }
}
