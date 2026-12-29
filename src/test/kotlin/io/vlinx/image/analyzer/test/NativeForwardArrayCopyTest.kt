package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeForwardArrayCopyTest {
    private fun graph(replacements: Map<Int,String> = emptyMap()) = NativeValueFlow.create(
        listOf("mov rbx, 0", "mov ebp, dword ptr [rdx + rbx*4]", "mov dword ptr [rdi + rbx*4], ebp",
            "inc rbx", "cmp rbx, rax", "jle 1", "ret").mapIndexed { n, original ->
            val s = replacements[n] ?: original
            NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
    @Test fun completeForwardElementOperation() {
        val copy = assertNotNull(NativeForwardArrayCopy.prove(graph(),1))
        assertEquals("rdx",copy.sourceBase); assertEquals("rdi",copy.targetBase)
        assertEquals(4,copy.elementBytes); assertEquals(6L,copy.end); assertTrue(copy.inclusive)
    }
    @Test fun incorrectStrideValueOrInductionReject() {
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(2 to "mov dword ptr [rdi + rbx*8], ebp")),1))
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(2 to "mov dword ptr [rdi + rbx*4], ecx")),1))
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(3 to "dec rbx")),1))
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(0 to "mov rbx, 1")),1))
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(4 to "cmp rbx, rbp")),1))
    }
    @Test fun loopCannotOverwriteItsPointerOrContainAnExtraEffect() {
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(1 to "mov edx, dword ptr [rdx + rbx*4]", 2 to "mov dword ptr [rdi + rbx*4], edx")),1))
        assertNull(NativeForwardArrayCopy.prove(graph(mapOf(3 to "call 100")),1))
    }
}
