package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeThrowObject
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeThrowObjectTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun thrownObjectMustBeTheInitializedAllocation() {
        val lines=listOf("lea rdi, [r14 + 120]", "mov qword ptr [rsp + 8], rdi", "call 100",
            "mov rdi, qword ptr [rsp + 8]", "lea rsi, [rsp + 32]", "call 200", "ret")
        assertEquals(5L,NativeThrowObject.unwind(graph(lines),2) { it == 5L })
        assertNull(NativeThrowObject.unwind(graph(lines.toMutableList().also { it[3]="lea rdi, [r14 + 128]" }),2) { it == 5L })
        assertNull(NativeThrowObject.unwind(graph(lines.toMutableList().also { it[3]="mov edi, dword ptr [rsp + 8]" }),2) { it == 5L })
    }
    @Test fun doNotMoveTheThrowAcrossObservableOrConditionalOperations() {
        val lines=listOf("lea rdi, [r14 + 120]", "mov qword ptr [rsp + 8], rdi", "call 100",
            "nop", "mov rdi, qword ptr [rsp + 8]", "call 200", "ret")
        for (middle in listOf("call 300", "je 6", "mov qword ptr [r14 + 160], rax"))
            assertNull(NativeThrowObject.unwind(graph(lines.toMutableList().also { it[3]=middle }),2) { it == 5L })
    }
}
