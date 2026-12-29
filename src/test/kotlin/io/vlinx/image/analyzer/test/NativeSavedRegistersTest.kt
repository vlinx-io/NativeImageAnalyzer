package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeSavedRegisters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeSavedRegistersTest {
    @Test fun avxSaveRestoreRetainsTheScalarRegisterAlias() {
        val code = mutableListOf("sub rsp, 64", "vmovdqu ymmword ptr [rsp], ymm0", "call 100",
            "vmovdqu ymm0, ymmword ptr [rsp]", "add rsp, 64", "ret")
        assertEquals(setOf("xmm0"), NativeSavedRegisters.prove(flow(code)))
        code[1] = "vmovdqu ymmword ptr [rsp], ymm1"
        assertEquals(emptySet(), NativeSavedRegisters.prove(flow(code)))
    }
    private fun flow(code: List<String>, preserved: Map<Long, Set<String>> = emptyMap(), exceptions: Map<Long, Set<Long>> = emptyMap()) =
        NativeValueFlow.create(code.mapIndexed { n, text -> NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) },
            preservedCalls = preserved, exceptionTargets = exceptions)!!

    @Test fun vectorSaveRestoreMustRetainTheEntireRegister() {
        val code=mutableListOf("sub rsp, 32", "movdqu xmmword ptr [rsp], xmm0", "call 100",
            "movdqu xmm0, xmmword ptr [rsp]", "add rsp, 32", "ret")
        assertEquals(setOf("xmm0"), NativeSavedRegisters.prove(flow(code)))
        code[3]="movsd xmm0, qword ptr [rsp]"
        assertEquals(emptySet(), NativeSavedRegisters.prove(flow(code)))
    }

    @Test
    fun nonLocalExitRequiresBothThreadSavedStackAndInstructionPointer() {
        fun model(code: List<String>) = NativeSavedRegisters.normalInstructions(code.mapIndexed { n, text ->
            NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })
        val code = mutableListOf("mov rdi, qword ptr [r15 + 88]", "mov rcx, qword ptr [r15 + 80]", "mov rsp, rdi", "jmp rcx")
        assertEquals("ud2", model(code)?.last()?.op)
        code[1] = "mov rcx, qword ptr [r15 + 88]"
        assertNull(model(code))
        code[1] = "mov rcx, qword ptr [rdi + 80]"
        assertNull(model(code))
        assertNull(model(listOf("jmp rax")))
    }

    @Test
    fun provesBalancedSaveRestoreAcrossNestedCallOnEveryReturn() {
        val code = mutableListOf("sub rsp, 32", "mov qword ptr [rsp + 24], rbx", "call 100",
            "mov rbx, qword ptr [rsp + 24]", "add rsp, 32", "ret")
        assertEquals(setOf("rbx"), NativeSavedRegisters.prove(flow(code)))
        code[3] = "mov ebx, dword ptr [rsp + 24]"
        assertEquals(emptySet(), NativeSavedRegisters.prove(flow(code)))
        code[3] = "mov rbx, qword ptr [rsp + 16]"
        assertEquals(emptySet(), NativeSavedRegisters.prove(flow(code)))
        code[3] = "mov rbx, qword ptr [rsp + 24]"
        code[2] = "je 5"
        assertEquals(emptySet(), NativeSavedRegisters.prove(flow(code)))
    }

    @Test
    fun preservedNormalCallStillClobbersExceptionalRegisters() {
        val code = listOf("mov rbx, qword ptr [r15 + 40]", "call 100", "mov rsi, rbx", "ret", "mov rdi, rbx", "ret")
        val graph = flow(code, mapOf(1L to setOf("rbx")), mapOf(1L to setOf(4L)))
        assertEquals(setOf(NativeValueFlow.Origin.ThreadLocalLoad(0, 40)), graph.pointer(3, NativeValueFlow.Location.Register("rsi"))?.origins)
        assertNull(graph.pointer(5, NativeValueFlow.Location.Register("rdi")))
        assertNull(flow(code).pointer(3, NativeValueFlow.Location.Register("rsi")))
    }
}
