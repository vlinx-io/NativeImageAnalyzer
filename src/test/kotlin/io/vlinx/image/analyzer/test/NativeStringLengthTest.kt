package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeStringLength
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class NativeStringLengthTest {
    private fun flow(coder: String): NativeValueFlow {
        val code = listOf("mov rax, qword ptr [r15 + 40]", "mov rbx, qword ptr [r15 + 40]",
            "mov ecx, dword ptr [rax + 4]", "mov edi, dword ptr [r14 + rcx*8 + 4]", coder, "shr edi, cl", "ret")
        return NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        })!!
    }

    @Test
    fun lengthUsesTheSameStringsValueAndCoder() {
        val flow = flow("movsx ecx, byte ptr [rax + 12]")
        val result = assertNotNull(NativeStringLength(flow).match(5))
        assertEquals(flow.pointer(2, NativeValueFlow.Location.Register("rax")), result.owner)
    }

    @Test
    fun differentOwnerOrDifferentByteFieldCannotBecomeLength() {
        assertNull(NativeStringLength(flow("movsx ecx, byte ptr [rbx + 12]")).match(5))
        assertNull(NativeStringLength(flow("movsx ecx, byte ptr [rax + 13]")).match(5))
    }
}
