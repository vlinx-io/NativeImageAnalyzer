package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeArrayReturnsTest {
    private fun infer(code: List<String>): NativeAllocationTypes.ArrayReturn? {
        val flow = NativeValueFlow.create(code.mapIndexed { i, text ->
            NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        })!!
        return NativeAllocationTypes(flow, { if (it == 100L) "[I" else null },
            { if (it == 1000L) true else null }).returnedArray()
    }
    private val fastSlow = listOf("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
        "mov rax, qword ptr [r15 + 40]", "test ecx, ecx", "je 10",
        "mov dword ptr [rax], edx", "mov dword ptr [rax + 4], edi", "jmp 13", "nop",
        "mov esi, edi", "mov rdi, rdx", "call 1000", "ret")

    @Test fun matchingFastAndSlowAllocationsIdentifyTheReturnedArray() {
        assertEquals(NativeAllocationTypes.ArrayReturn("[I", 6, setOf(13)), infer(fastSlow))
    }

    @Test fun matchingTypesWithoutMatchingLengthsAreInsufficient() {
        assertNull(infer(fastSlow.toMutableList().apply { this[10] = "mov esi, 1" }))
        assertNull(infer(fastSlow.toMutableList().apply { this[7] = "nop" }))
    }

    @Test fun twoAllocationsOnOnePathAreNotOneAllocation() {
        assertNull(infer(listOf("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx", "mov dword ptr [rax + 4], edi",
            "test ecx, ecx", "je 11", "mov esi, edi", "mov rdi, rdx", "call 1000", "ret")))
    }
}
