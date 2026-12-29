package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationExtent
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeAllocationExtentTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun allocationExtentRequiresReservationOfTheComputedEnd() {
        val lines=listOf("mov rax, qword ptr [r15 + 72]", "lea rcx, [rax + 48]",
            "mov qword ptr [r15 + 72], rcx", "mov rdi, rax", "ret")
        fun prove(code:List<String>): NativeAllocationExtent.Extent? {
            val flow=graph(code)
            return NativeAllocationExtent.prove(flow,flow.pointer(4,NativeValueFlow.Location.Register("rdi"))!!)
        }
        assertEquals(NativeAllocationExtent.Extent(48,setOf(2)),prove(lines))
        for (store in listOf("mov qword ptr [r15 + 80], rcx", "mov qword ptr [r15 + 72], rdx", "mov dword ptr [r15 + 72], ecx"))
            assertNull(prove(lines.toMutableList().also { it[2]=store }))
    }
}
