package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeConstantHeap
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeConstantHeapTest {
    private val code = listOf("mov rdi, qword ptr [r15 + 40]", "lea rcx, [r14 + 100]",
        "sub rcx, r14", "shl rcx, 2", "mov dword ptr [rdi], ecx", "lea rdx, [rdi + 16]",
        "sub rdx, r14", "shr rdx, 3", "mov dword ptr [rdi + 4], edx", "lea rax, [r14 + 200]",
        "sub rax, r14", "shl rax, 2", "mov dword ptr [rdi + 16], eax", "mov dword ptr [rdi + 20], 0",
        "mov rsi, rdi", "nop")
    private fun proof(code: List<String>): Boolean {
        val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        })!!
        val heap = NativeConstantHeap(flow, { when(it) { 100L -> "java.lang.String"; 200L -> "[B"; else -> null } },
            { when(it) { 500L -> "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance"
                501L -> "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray"; else -> null } })
        return heap.emptyString(code.lastIndex.toLong(), "rsi")
    }
    private fun changed(index: Int, text: String) = code.toMutableList().also { it[index] = text }

    @Test fun coallocatedStringAndEmptyByteArrayAreProvedFromActualFields() {
        assertTrue(proof(code))
        assertFalse(proof(changed(13, "mov dword ptr [rdi + 20], 1")))
        assertFalse(proof(changed(5, "lea rdx, [rdi + 8]")))
        assertFalse(proof(changed(1, "lea rcx, [r14 + 200]")))
        assertFalse(proof(changed(14, "mov esi, edi")))
    }

    @Test fun unknownAliasesCallsAndBypassedInitializationAreRejected() {
        assertFalse(proof(code.dropLast(1) + listOf("mov dword ptr [rbx + 32], 0", "nop")))
        assertFalse(proof(code.dropLast(1) + listOf("call 999", "nop")))
        assertFalse(proof(changed(9, "jne 14")))
    }

    @Test fun slowAllocationKeepsStringAndArrayIdentitiesSeparate() {
        val slow = listOf("lea rdi, [r14 + 100]", "sub rdi, r14", "shl rdi, 2", "call 500", "mov rbx, rax",
            "lea rdi, [r14 + 200]", "sub rdi, r14", "shl rdi, 2", "mov esi, 0", "call 501",
            "sub rax, r14", "shr rax, 3", "mov dword ptr [rbx + 4], eax", "mov rsi, rbx", "nop")
        assertTrue(proof(slow))
        assertFalse(proof(slow.toMutableList().also { it[8] = "mov esi, 4" }))
    }
}
