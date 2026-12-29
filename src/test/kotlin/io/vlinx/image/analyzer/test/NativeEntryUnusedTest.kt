package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeEntryUnused
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeEntryUnusedTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun capturesAndImplicitCallInputsCannotBecomeStateless() {
        for (use in listOf("mov eax, dword ptr [rdi + 16]", "mov rax, rdi", "call 100", "mov dil, 0", "add rdi, 1"))
            assertFalse(NativeEntryUnused.prove(graph(listOf(use,"ret")),"rdi"),use)
        assertTrue(NativeEntryUnused.prove(graph(listOf("mov edi, 1","call 100","ret")),"rdi"))
        assertTrue(NativeEntryUnused.prove(graph(listOf("xor edi, edi","call 100","ret")),"rdi"))
    }
}
