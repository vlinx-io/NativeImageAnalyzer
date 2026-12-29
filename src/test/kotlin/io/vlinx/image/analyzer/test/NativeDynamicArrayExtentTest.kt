package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeDynamicArrayExtentTest {
    private fun proof(replacements: Map<Int,String> = emptyMap()): Set<Long>? {
        val lines=listOf("mov ecx, dword ptr [rdi + 4]","mov rsi, qword ptr [r15 + 40]", "mov ebx, ecx",
            "shl rbx, 2","lea rbx, [rbx + 15]","and rbx, -8","mov rbp, rbx","add rbp, rsi",
            "mov qword ptr [r15 + 40], rbp","ret")
        val flow=NativeValueFlow.create(lines.mapIndexed { n,line ->
            val s=replacements[n] ?: line
            NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
        })!!
        val owner=flow.pointer(2,NativeValueFlow.Location.Register("rsi"))!!
        val length=NativeScalarFlow(flow).value(2,"ecx")!!
        return NativeDynamicArrayExtent.commits(flow,owner,length,4)
    }
    @Test fun fullWidthAlignedDynamicReservation() { assertEquals(setOf(8L),proof()) }
    @Test fun incorrectPaddingOrTruncatedMultiplicationReject() {
        assertNull(proof(mapOf(4 to "lea rbx, [rbx + 7]")))
        assertNull(proof(mapOf(3 to "shl ebx, 2")))
        assertNull(proof(mapOf(3 to "shl rbx, 3")))
        assertNull(proof(mapOf(8 to "mov qword ptr [r15 + 48], rbp")))
    }
}
