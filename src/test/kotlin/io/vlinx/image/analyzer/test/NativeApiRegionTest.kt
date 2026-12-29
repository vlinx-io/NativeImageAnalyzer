package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeApiRegion
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeApiRegionTest {
    private fun flow(vararg lines: String) = NativeValueFlow.create(lines.mapIndexed { n, text ->
        NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!
    @Test fun alternativeImplementationsMustEachInvokeExactlyOnce() {
        val graph = flow("test edi, edi", "je 4", "call 100", "jmp 5", "call 101", "ret")
        assertTrue(NativeApiRegion.prove(graph, 0, 5, setOf(2, 4), emptyList(), { false }, { false }))
        assertFalse(NativeApiRegion.prove(graph, 0, 5, setOf(2), emptyList(), { it == 4L }, { false }))
        val twice = flow("call 100", "call 101", "ret")
        assertFalse(NativeApiRegion.prove(twice, 0, 2, setOf(0, 1), emptyList(), { false }, { false }))
    }
    @Test fun userWritesUnknownCallsAndHiddenLoopsRejectLifting() {
        val write = flow("mov dword ptr [rdi + 12], 1", "call 100", "ret")
        assertFalse(NativeApiRegion.prove(write, 0, 2, setOf(1), emptyList(), { false }, { false }))
        val unknown = flow("call 200", "call 100", "ret")
        assertFalse(NativeApiRegion.prove(unknown, 0, 2, setOf(1), emptyList(), { false }, { false }))
        val loop = flow("test edi, edi", "je 0", "call 100", "ret")
        assertFalse(NativeApiRegion.prove(loop, 0, 3, setOf(2), emptyList(), { false }, { false }))
    }
    @Test fun onlyProvedImplicitFailureMayAvoidTheInvocation() {
        val graph = flow("test edi, edi", "je 4", "call 100", "jmp 5", "call 200", "ret")
        assertTrue(NativeApiRegion.prove(graph, 0, 5, setOf(2), emptyList(), { false }, { it == 4L }))
        assertFalse(NativeApiRegion.prove(graph, 0, 5, setOf(2), emptyList(), { false }, { false }))
    }
}
