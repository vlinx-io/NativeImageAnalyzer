package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeReturnedField
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeReturnedFieldTest {
    private fun flow(code: List<String>) = NativeValueFlow.create(code.mapIndexed { index, text ->
        NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    }, entryArguments = true)!!
    private val body = listOf("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 16], rbx",
        "call 99", "sub rax, r14", "shr rax, 3", "mov rbx, qword ptr [rsp + 16]", "mov dword ptr [rbx + 8], eax")

    @Test fun messageStoreMustReachTheReturnedOwner() {
        assertEquals(setOf(2L), NativeReturnedField.producers(flow(body + listOf("mov rax, rbx", "ret")), 8))
        assertNull(NativeReturnedField.producers(flow(body + listOf("mov rax, qword ptr [r15 + 40]", "ret")), 8))
        assertNull(NativeReturnedField.producers(flow(body + listOf("mov rax, rbx", "ret")), 12))
    }

    @Test fun laterOverwritesAndEscapingCallsInvalidateTheSummary() {
        for (tail in listOf(listOf("mov dword ptr [rbx + 8], 0"), listOf("mov rdi, rbx", "call 98"),
                listOf("mov dword ptr [r14 + rcx*8 + 8], 0"), listOf("mov dword ptr [rcx + 32], 0"))) {
            assertNull(NativeReturnedField.producers(flow(body + tail + listOf("mov rax, rbx", "ret")), 8))
        }
        assertEquals(setOf(2L), NativeReturnedField.producers(flow(body + listOf("mov dword ptr [rbx + 12], 0", "mov rax, rbx", "ret")), 8))
        val card = listOf("mov rax, rbx", "mov rdi, rax", "and rdi, -0x80000",
            "lea rcx, [rdi + 0x830]", "sub rax, rcx", "shr rax, 9",
            "mov byte ptr [rdi + rax + 0x30], 0", "mov rax, rbx", "ret")
        assertEquals(setOf(2L), NativeReturnedField.producers(flow(body + card), 8))
    }

    @Test fun aPathWithoutInitializationCannotBorrowAnotherPathsMessage() {
        val code = body.take(6) + listOf("test ecx, ecx", "je 9", body.last(), "mov rax, rbx", "ret")
        assertNull(NativeReturnedField.producers(flow(code), 8))
    }

    @Test fun scalarInputsFollowCopiesButNotArithmeticOrUnknownCalls() {
        val code = listOf("mov eax, edi", "mov ebp, esi", "mov esi, eax", "mov ecx, ebp", "call 99", "ret")
        assertEquals("rdi", NativeReturnedField.entryArgument(flow(code), 4, "rsi"))
        assertEquals("rsi", NativeReturnedField.entryArgument(flow(code), 4, "rcx"))
        assertNull(NativeReturnedField.entryArgument(flow(code), 5, "rsi"))
        assertNull(NativeReturnedField.entryArgument(flow(listOf("add edi, 1", "ret")), 1, "rdi"))
        assertNull(NativeReturnedField.entryArgument(flow(listOf("mov di, si", "ret")), 1, "rdi"))
    }
}
