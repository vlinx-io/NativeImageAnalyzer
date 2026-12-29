package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeReceiverReadOnly
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeReceiverReadOnlyTest {
    private fun proof(body: List<String>): Boolean {
        val prefix = listOf("xor esi, esi", "xor edx, edx", "xor ecx, ecx", "xor r8d, r8d", "xor r9d, r9d")
        val instructions = (prefix + body).mapIndexed { n, s ->
            NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', "")) }
        return NativeReceiverReadOnly.prove(NativeValueFlow.create(instructions, entryArguments = true)!!, setOf(8))
    }
    @Test fun readerMustConsumeOnlyKnownFieldsAndNeverPublishOwner() {
        assertTrue(proof(listOf("mov esi, dword ptr [rdi + 8]", "mov edi, 0", "call 100", "ret")))
        assertFalse(proof(listOf("mov esi, dword ptr [rdi + 12]", "mov edi, 0", "call 100", "ret")))
        assertFalse(proof(listOf("mov rsi, rdi", "mov edi, 0", "call 100", "ret")))
        assertFalse(proof(listOf("mov qword ptr [rsp + 8], rdi", "mov edi, 0", "ret")))
        assertFalse(proof(listOf("call 100", "ret")))
        assertFalse(proof(listOf("mov dword ptr [rdi + 8], 0", "ret")))
    }
}
