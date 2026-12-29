package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class EntryStorageTest {
    private fun graph(vararg code: String): SsaFunction = SsaBuilder(NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!).build()
    private fun prove(ssa: SsaFunction, kind: Set<String> = emptySet()) = EntryStorage.prove(ssa, Loc.Reg("rdi"),
        { listOfNotNull(it.env[Loc.Reg("rsi")]) }, { listOfNotNull(it.env[Loc.Reg("rax")]) }, { kind })

    @Test fun readsAfterSpillsAndScalarCallsEstablishOnlyStorage() {
        val result = prove(graph("sub rsp, 32", "mov qword ptr [rsp + 16], rdi", "mov esi, 81", "call 100",
            "mov rbx, qword ptr [rsp + 16]", "mov eax, dword ptr [rbx + 4]", "ret"))
        assertEquals(listOf(StructuralFields.Slot(4, 4, "int")), result)
    }

    @Test fun nullChecksAndMultipleScalarReadsAreAllowed() {
        assertEquals(listOf(StructuralFields.Slot(4, 4, "int"), StructuralFields.Slot(8, 8, "long")),
            prove(graph("cmp rdi, r14", "je 5", "mov eax, dword ptr [rdi + 4]",
                "add rax, qword ptr [rdi + 8]", "ret", "xor eax, eax", "ret")))
    }

    @Test fun escapesWritesIdentityAndTypeObservationBlockContracts() {
        for (code in listOf(
            arrayOf("mov eax, dword ptr [rdi + 4]", "mov rax, rdi", "ret"),
            arrayOf("mov eax, dword ptr [rdi + 4]", "mov rsi, rdi", "call 100", "ret"),
            arrayOf("mov eax, dword ptr [rdi + 4]", "mov qword ptr [rsi + 8], rdi", "ret"),
            arrayOf("mov eax, dword ptr [rdi + 4]", "mov dword ptr [rdi + 4], 2", "ret"),
            arrayOf("mov eax, dword ptr [rdi + 4]", "cmp rdi, rsi", "je 4", "ret", "ret"),
            arrayOf("mov eax, dword ptr [rdi]", "ret"),
            arrayOf("mov eax, dword ptr [rdi + rsi*4 + 8]", "ret"),
            arrayOf("mov ebx, edi", "mov eax, dword ptr [rbx + 4]", "ret")
        )) assertNull(prove(graph(*code)), code.joinToString("; "))
    }

    @Test fun conflictingWidthsReferenceLoadsAndFloatingLoadsAreDistinct() {
        assertNull(prove(graph("mov eax, dword ptr [rdi + 4]", "add rax, qword ptr [rdi + 4]", "ret")))
        assertNull(prove(graph("mov eax, dword ptr [rdi + 4]", "ret"), setOf("ref")))
        assertEquals(listOf(StructuralFields.Slot(8, 8, "double")),
            prove(graph("mov rax, qword ptr [rdi + 8]", "ret"), setOf("fp")))
    }
}
