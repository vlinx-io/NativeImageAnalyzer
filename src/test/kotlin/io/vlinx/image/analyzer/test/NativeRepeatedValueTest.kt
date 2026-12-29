package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeRepeatedValue
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeRepeatedValueTest {
    private fun graph(code: List<String>) = NativeValueFlow.create(code.mapIndexed { n, s ->
        NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', "")) }, entryArguments = true)!!
    @Test fun sharedReceiverSurvivesCallsOnlyThroughProvedSpills() {
        val code = listOf("mov qword ptr [rsp + 16], rdi", "call 99", "mov rdi, qword ptr [rsp + 16]", "call 99", "ret")
        assertEquals(1L to 3L, NativeRepeatedValue.pair(graph(code), setOf(1, 3), "rdi"))
        assertNull(NativeRepeatedValue.pair(graph(code.toMutableList().also { it[2] = "mov rdi, rsi" }), setOf(1, 3), "rdi"))
        assertNull(NativeRepeatedValue.pair(graph(code.toMutableList().also { it[2] = "mov edi, dword ptr [rsp + 16]" }), setOf(1, 3), "rdi"))
    }
    @Test fun cyclicCallLifetimesAreNotClaimedAsSeparateDispatches() {
        val code = listOf("mov qword ptr [rsp + 16], rdi", "call 99", "mov rdi, qword ptr [rsp + 16]", "call 99", "jmp 1")
        assertNull(NativeRepeatedValue.pair(graph(code), setOf(1, 3), "rdi"))
    }
}
