package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeEquivalentExit
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeEquivalentExitTest {
    private fun proof(last: List<String>): Long? {
        val lines = listOf("lea rax, [r14 + 64]", "lea rbx, [r14 + 128]", "test edi, edi", "je 7",
            "mov qword ptr [rsp + 8], rax", "call 100", "ret") + last
        val flow = NativeValueFlow.create(lines.mapIndexed { n, s -> NativeValueFlow.Instruction(n.toLong(), 1,
            s.substringBefore(' '), s.substringAfter(' ', "")) })!!
        return NativeEquivalentExit(flow, 5).destination(7)
    }
    @Test fun shortcutStoresMustAgreeWithTheReplacementPath() {
        assertEquals(6L, proof(listOf("mov qword ptr [rsp + 8], rax", "jmp 6")))
        assertNull(proof(listOf("mov qword ptr [rsp + 8], rbx", "jmp 6")))
        assertEquals(7L, proof(listOf("mov qword ptr [rbx + 8], rax", "jmp 6")))
        assertEquals(7L, proof(listOf("call 200", "jmp 6")))
        assertNull(proof(listOf("nop", "jmp 7")))
    }
}
