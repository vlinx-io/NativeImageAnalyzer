package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeThreadInterrupt
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeWordConstant
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeThreadInterruptTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun clearMustMatchTheTestedThreadField() {
        val code=listOf("mov edx, dword ptr [r15 + 88]", "lea rcx, [r14 + rdx*8]", "test edx, edx", "je 10",
            "cmp byte ptr [r14 + rdx*8 + 123], 0", "jne 8", "ret", "nop", "mov byte ptr [r14 + rdx*8 + 123], 0", "ret", "ret")
        val tail=assertNotNull(NativeThreadInterrupt.tail(graph(code),0))
        assertEquals(6L,tail.normal);assertEquals(8L,tail.interrupted);assertEquals(10L,tail.nullThread)
        for (replacement in listOf("mov byte ptr [r14 + rdx*8 + 124], 0", "mov byte ptr [r14 + rdx*8 + 123], 1")) {
            assertNull(NativeThreadInterrupt.tail(graph(code.toMutableList().also { it[8]=replacement }),0))
        }
    }
    @Test fun nativeLongConstantsMustNotPassThroughIntTruncation() {
        assertEquals(9_000_000_000L,NativeWordConstant.value(graph(listOf("mov rdi, 9000000000","ret")),1,"rdi"))
        assertEquals(0xffffffffL,NativeWordConstant.value(graph(listOf("mov edi, -1","ret")),1,"rdi"))
        assertEquals(-1L,NativeWordConstant.value(graph(listOf("mov rdi, -1","ret")),1,"rdi"))
        assertNull(NativeWordConstant.value(graph(listOf("mov di, 1","ret")),1,"rdi"))
    }
    @Test fun truncatedInterruptTailIsUnknown() {
        assertNull(NativeThreadInterrupt.tail(graph(listOf("ret")),0))
        assertNull(NativeThreadInterrupt.tail(graph(listOf("nop","ret")),0))
    }
}
