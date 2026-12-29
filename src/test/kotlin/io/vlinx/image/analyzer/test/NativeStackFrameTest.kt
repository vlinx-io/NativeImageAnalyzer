package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeStackFrame
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeStackFrameTest {
    private fun frame(vararg code: String) = NativeStackFrame(NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!)

    @Test fun guardedFrameAllocationDistinguishesSpillsFromIncomingSlots() {
        val frame = frame("lea rbx, [rsp - 0x38]", "cmp rbx, qword ptr [r15 + 8]", "jbe 100",
            "mov rsp, rbx", "call 100", "ret")
        assertEquals(16L, frame.address(5, "dword ptr [rsp + 0x48]"))
        assertEquals(-4L, frame.address(5, "dword ptr [rsp + 0x34]"))
        assertNull(frame.address(5, "qword ptr [rbx + 0x48]"))
    }
    @Test fun conflictingPathsAndTruncatedPointersRemainUnknown() {
        assertNull(frame("test eax, eax", "je 3", "sub rsp, 8", "ret").address(3, "qword ptr [rsp + 16]"))
        assertNull(frame("mov ebx, esp", "mov rsp, rbx", "ret").address(2, "qword ptr [rsp + 16]"))
    }
    @Test fun balancedLoopsDoNotInventAnAccumulatingFrame() {
        val f = frame("sub rsp, 32", "push rax", "pop rax", "test edi, edi", "jne 1", "ret")
        assertEquals(16L, f.address(5, "qword ptr [rsp + 48]"))
        assertNull(f.address(5, "qword ptr [rsp + rax*8]"))
    }
    @Test fun inMethodCallExceptionRestoresOnlyTheCallerStackPointer() {
        val instructions = listOf("sub rsp, 32", "mov rbp, rsp", "call 100", "ret", "mov rax, qword ptr [rsp + 48]", "ret")
            .mapIndexed { i, s -> NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', "")) }
        val f = NativeStackFrame(NativeValueFlow.create(instructions, exceptionTargets = mapOf(2L to setOf(4L)))!!)
        assertEquals(16L, f.address(4, "qword ptr [rsp + 48]"))
        assertNull(f.address(4, "qword ptr [rbp + 48]"))
    }
}
