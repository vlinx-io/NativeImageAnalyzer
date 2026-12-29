package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.Signatures
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class EntryPointerReadsTest {
    private fun reads(vararg code: String) = Signatures.entryReads(NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!)

    @Test fun spillAcrossCallAndNonArgumentRegisterRetainPointerUse() {
        val result = reads("sub rsp, 32", "mov qword ptr [rsp + 16], rdi", "call 100",
            "mov rbx, qword ptr [rsp + 16]", "mov eax, dword ptr [rbx + 4]", "ret")
        assertEquals(Signatures.EntryRead(8, true), result["rdi"])
    }

    @Test fun storesAndUnanimousBranchCopiesRetainPointerUse() {
        val result = reads("test esi, esi", "je 4", "mov rbx, rdi", "jmp 5", "mov rbx, rdi",
            "mov dword ptr [rbx + 8], 1", "ret")
        assertEquals(Signatures.EntryRead(8, true), result["rdi"])
        assertEquals(Signatures.EntryRead(4, false), result["rsi"])
    }

    @Test fun clobbersTruncationsArithmeticAndConflictingRootsAreNotProof() {
        for (code in listOf(
            arrayOf("mov rax, rdi", "call 100", "mov eax, dword ptr [rdi + 4]", "ret"),
            arrayOf("mov ebx, edi", "mov eax, dword ptr [rbx + 4]", "ret"),
            arrayOf("lea rbx, [rdi + 8]", "mov eax, dword ptr [rbx + 4]", "ret"),
            arrayOf("test esi, esi", "je 4", "mov rbx, rdi", "jmp 5", "mov rbx, rdx", "mov eax, dword ptr [rbx + 4]", "ret"),
            arrayOf("mov qword ptr [rsp + 16], rdi", "mov dword ptr [rsp + 16], 0", "mov rbx, qword ptr [rsp + 16]", "mov eax, dword ptr [rbx + 4]", "ret")
        )) assertFalse(reads(*code)["rdi"]?.pointer == true, code.joinToString("; "))
    }

    @Test fun wideScalarCopiesAndAddressCalculationsRemainScalars() {
        assertEquals(Signatures.EntryRead(8, false), reads("mov rbx, rdi", "add rbx, 3", "ret")["rdi"])
        assertEquals(Signatures.EntryRead(8, false), reads("lea rbx, [rdi + 4]", "ret")["rdi"])
    }
}
