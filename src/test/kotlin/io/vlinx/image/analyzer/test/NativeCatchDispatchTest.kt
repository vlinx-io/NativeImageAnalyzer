package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.NativeCatchDispatch
import io.vlinx.image.analyzer.binfile.NativeMethodExtent
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeCatchDispatchTest {
    private fun code(lines: List<String>) = lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) }.associateBy { it.address }
    @Test fun cleanupOrOrdinaryIntegerChecksDoNotProveATypedCatch() {
        val lines=listOf("mov edx, dword ptr [rax]", "shr edx, 5", "cmp edx, 123", "je 4", "ret")
        assertTrue(NativeCatchDispatch.isTyped(code(lines),0) { "java.lang.Exception" })
        assertFalse(NativeCatchDispatch.isTyped(code(lines),0) { null })
        for ((index, replacement) in listOf(0 to "mov edx, dword ptr [rdi]", 1 to "shr ecx, 5", 2 to "cmp eax, 123"))
            assertFalse(NativeCatchDispatch.isTyped(code(lines.toMutableList().also { it[index]=replacement }),0) { "java.lang.Exception" })
    }
    @Test fun extendingTypedHandlersDoesNotIncludeUnrelatedCleanupRoots() {
        val code=listOf(NativeMethodExtent.Instruction(0,1,"call"),NativeMethodExtent.Instruction(1,1,"ret"),
            NativeMethodExtent.Instruction(2,1,"ret"),NativeMethodExtent.Instruction(3,1,"ret"))
        assertEquals(2L,NativeMethodExtent.end(code,0,2,4,mapOf(1L to 3L),entryHandlers=emptySet()))
        assertEquals(4L,NativeMethodExtent.end(code,0,2,4,mapOf(1L to 3L),entryHandlers=setOf(3)))
    }
}
