package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeFieldRead
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeFieldReadTest {
    private val owner=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")),NativeValueFlow.Encoding.ADDRESS)
    private fun graph(lines:List<String>)=NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) },entryArguments=true)!!
    @Test fun referenceGetterFollowsTheReceiverAndCompressedLoad() {
        val lines=listOf("mov qword ptr [rsp + 8], rdi","mov rcx, qword ptr [rsp + 8]",
            "mov edx, dword ptr [rcx + 44]", "mov eax, edx", "lea rax, [r14 + rax*8]", "ret")
        assertEquals(NativeFieldRead.Read(44,4),NativeFieldRead.reference(graph(lines),5,"rax",owner))
        assertNull(NativeFieldRead.reference(graph(lines.toMutableList().also { it[2]="mov edx, dword ptr [rsi + 44]" }),5,"rax",owner))
        assertNull(NativeFieldRead.reference(graph(lines.toMutableList().also { it[4]="lea rax, [r14 + rax*4]" }),5,"rax",owner))
    }
    @Test fun scalarFieldCopiesRetainTheirStackWidth() {
        val lines = listOf("mov eax, dword ptr [rdi + 28]", "mov dword ptr [rsp + 12], eax",
            "mov ecx, dword ptr [rsp + 12]", "ret")
        assertEquals(NativeFieldRead.Read(28, 4), NativeFieldRead.scalar(graph(lines), 3, "ecx", owner))
        assertNull(NativeFieldRead.scalar(graph(lines.toMutableList().also { it[2] = "mov rcx, qword ptr [rsp + 12]" }), 3, "rcx", owner))
    }
    @Test fun arithmeticOrAmbiguousFieldSourcesAreNotPlainGetters() {
        assertNull(NativeFieldRead.scalar(graph(listOf("mov eax, dword ptr [rdi + 16]","add eax, 1","ret")),2,"rax",owner))
        val flow=graph(listOf("test esi, esi","je 4","mov eax, dword ptr [rdi + 16]","jmp 5",
            "mov eax, dword ptr [rdi + 20]","ret"))
        assertNull(NativeFieldRead.scalar(flow,5,"rax",owner))
    }
}
