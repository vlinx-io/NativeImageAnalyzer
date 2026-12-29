package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeNaturalLoop
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeNaturalLoopTest {
    private fun graph(vararg code: String, terminating: Set<Long> = emptySet()) = NativeValueFlow.create(
        code.mapIndexed { i, text -> NativeValueFlow.Instruction(i.toLong(), 1,
            text.substringBefore(' '), text.substringAfter(' ', "")) }, terminatingCalls = terminating)!!

    @Test fun nestedLoopsInOneStronglyConnectedComponentHaveDifferentExits() {
        val flow = graph("jmp 1", "je 5", "mov ecx, 0", "inc ecx", "jl 3", "inc edi", "jl 1", "ret")
        assertEquals(setOf(1L,2L,3L,4L,5L,6L), NativeNaturalLoop.prove(flow,1)?.members)
        assertEquals(setOf(7L), NativeNaturalLoop.prove(flow,1)?.normalExits)
        assertEquals(setOf(3L,4L), NativeNaturalLoop.prove(flow,3)?.members)
        assertEquals(setOf(5L), NativeNaturalLoop.prove(flow,3)?.normalExits)
    }

    @Test fun coldLayoutAndMultipleBackEdgesDoNotSelectAnInternalFollow() {
        val flow = graph("jmp 1", "je 6", "inc eax", "jne 1", "ret", "ret", "inc ebx", "jmp 1")
        assertEquals(setOf(1L,2L,3L,6L,7L), NativeNaturalLoop.prove(flow,1)?.members)
        assertEquals(setOf(4L), NativeNaturalLoop.prove(flow,1)?.normalExits)
    }

    @Test fun bypassedHeaderAndUnknownExitCannotAuthorizeRecovery() {
        assertNull(NativeNaturalLoop.prove(graph("je 2", "inc eax", "jne 1", "ret"),1))
        assertNull(NativeNaturalLoop.prove(graph("inc eax", "je 5", "jne 0", "ret", "ret", "jmp 100"),0))
        assertNull(NativeNaturalLoop.prove(graph("inc eax", "je 100", "jne 0", "ret"),0))
    }

    @Test fun onlyProvedUncaughtThrowsAreExcludedFromNormalExits() {
        val code = arrayOf("inc eax", "je 5", "jne 0", "ret", "ret", "call 100")
        val flow = graph(*code, terminating = setOf(5))
        assertEquals(setOf(3L), NativeNaturalLoop.prove(flow,0)?.normalExits)
        assertTrue(NativeNaturalLoop.throwOnly(flow,5))
        assertFalse(NativeNaturalLoop.throwOnly(flow,0))
        assertFalse(NativeNaturalLoop.throwOnly(flow,3))
        assertFalse(NativeNaturalLoop.throwOnly(graph("jmp 0"),0))
        assertNull(NativeNaturalLoop.prove(graph(*code),0))
        val caught = NativeValueFlow.create(flow.instructions.values.toList(),
            exceptionTargets = mapOf(5L to setOf(3L)), terminatingCalls = setOf(5L))!!
        assertFalse(NativeNaturalLoop.throwOnly(caught,5))
    }
}
