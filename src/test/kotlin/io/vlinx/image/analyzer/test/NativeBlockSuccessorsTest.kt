package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeBlockSuccessors
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeBlockSuccessorsTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { index, text ->
        NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    @Test fun aRegionFollowDoesNotBypassItsTwoArms() {
        val flow = graph("cmp edi, 0", "je 4", "mov eax, 1", "jmp 5", "mov eax, 2", "ret")
        assertEquals(setOf(2L, 4L), NativeBlockSuccessors.targets(flow, 0, setOf(0, 2, 4, 5)))
        assertEquals(setOf(5L), NativeBlockSuccessors.targets(flow, 2, setOf(0, 2, 4, 5)))
    }

    @Test fun nativeBackEdgesAndTerminalPathsRemainDistinct() {
        val flow = graph("inc eax", "cmp eax, 4", "jl 0", "ret")
        assertEquals(setOf(0L, 3L), NativeBlockSuccessors.targets(flow, 0, setOf(0, 3)))
        assertEquals(emptySet(), NativeBlockSuccessors.targets(flow, 3, setOf(0, 3)))
    }

    @Test fun externalAndIncompleteTransfersCannotAuthorizePruning() {
        assertNull(NativeBlockSuccessors.targets(graph("je 100", "ret"), 0, setOf(0, 1)))
        assertNull(NativeBlockSuccessors.targets(graph("mov eax, 1"), 0, setOf(0)))
        assertNull(NativeBlockSuccessors.targets(graph("nop", "jne 0"), 0, setOf(0)))
        assertNull(NativeBlockSuccessors.targets(graph("ret"), 5, setOf(5)))
    }

    @Test fun caughtCallsRequireTheirExceptionEdges() {
        val code = graph("call 100", "ret", "ret").instructions.values.toList()
        val caught = NativeValueFlow.create(code, exceptionTargets = mapOf(0L to setOf(2L)))!!
        assertNull(NativeBlockSuccessors.targets(caught, 0, setOf(0, 1, 2)))
        val terminal = NativeValueFlow.create(code, terminatingCalls = setOf(0L))!!
        assertEquals(emptySet(), NativeBlockSuccessors.targets(terminal, 0, setOf(0, 1, 2)))
    }
}
