package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeNullableCallResultTest {
    private fun graph(test: String, copy: String = "mov rdi, rax") = NativeValueFlow.create(
        listOf("call 100", test, "je 5", copy, "jmp 6", "mov rdi, r14", "call 200").mapIndexed { n, s ->
            NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        }, entryArguments = true)!!
    @Test fun nullBranchBelongsToTheSameProducer() {
        assertEquals(setOf(NativeValueFlow.Origin.Call(0,100)), NativeNullableCallResult.calls(graph("cmp rax, r14"),6,"rdi"))
        assertNull(NativeNullableCallResult.calls(graph("cmp rsi, r14"),6,"rdi"))
    }
    @Test fun partialCopiesAndDifferentValuesReject() {
        assertNull(NativeNullableCallResult.calls(graph("cmp rax, r14", "mov edi, eax"),6,"rdi"))
        assertNull(NativeNullableCallResult.calls(graph("cmp rax, r14", "mov rdi, rsi"),6,"rdi"))
    }
}
