package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.NativeMethodExtent
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class NativeMethodExtentTest {
    private fun code(vararg ops: Pair<String, Long?>) = ops.mapIndexed { n, (op, target) ->
        NativeMethodExtent.Instruction(n.toLong(), 1, op, target) }
    @Test fun exceptionOnlyTailStopsBeforePaddingAndNextMethod() {
        val code = code("call" to 90L, "ret" to null, "mov" to null, "call" to 99L, "int3" to null, "nop" to null)
        assertEquals(5L, NativeMethodExtent.end(code, 0, 2, 6, mapOf(1L to 2L)))
        assertEquals(4L, NativeMethodExtent.end(code, 0, 2, 6, mapOf(1L to 2L), setOf(3)))
        assertEquals(2L, NativeMethodExtent.end(code, 0, 2, 6, emptyMap()))
        assertEquals(2L, NativeMethodExtent.end(code, 0, 2, 6, mapOf(1L to 6L)))
    }
    @Test fun handlerBranchesAndFurtherExceptionEdgesAreIncluded() {
        val code = code("call" to 90L, "ret" to null, "call" to 99L, "jmp" to 1L,
            "mov" to null, "ret" to null, "nop" to null)
        assertEquals(6L, NativeMethodExtent.end(code, 0, 2, 7, mapOf(1L to 2L, 3L to 4L)))
        assertEquals(4L, NativeMethodExtent.end(code, 0, 2, 7, mapOf(1L to 2L)))
        assertEquals(2L, NativeMethodExtent.end(code.filterNot { it.address == 4L }, 0, 2, 7, mapOf(1L to 2L, 3L to 4L)))
    }
    @Test fun coldOrdinaryBranchesCanReturnToTheAlreadyDecodedBody() {
        val code = code("test" to null, "je" to 5L, "mov" to null, "ret" to null,
            "nop" to null, "mov" to null, "jmp" to 2L, "int3" to null)
        assertEquals(7L, NativeMethodExtent.end(code, 0, 4, 8, emptyMap()))
        assertEquals(4L, NativeMethodExtent.end(code, 0, 4, 5, emptyMap()))
        assertEquals(4L, NativeMethodExtent.end(code.filterNot { it.address == 5L }, 0, 4, 8, emptyMap()))
    }
    @Test fun callsAndUnreachablePaddingDoNotExtendTheMethod() {
        val code = code("call" to 4L, "ret" to null, "nop" to null, "nop" to null,
            "mov" to null, "ret" to null)
        assertEquals(2L, NativeMethodExtent.end(code, 0, 2, 6, emptyMap()))
    }

    @Test fun aConservativeCutInsideAReachableInstructionDoesNotLoseItsContinuation() {
        val code = listOf(NativeMethodExtent.Instruction(0, 2, "je", 4),
            NativeMethodExtent.Instruction(2, 1, "ret"), NativeMethodExtent.Instruction(3, 1, "nop"),
            NativeMethodExtent.Instruction(4, 5, "mov"), NativeMethodExtent.Instruction(9, 2, "jmp", 2),
            NativeMethodExtent.Instruction(11, 1, "int3"))
        assertEquals(11L, NativeMethodExtent.end(code, 0, 7, 12, emptyMap()))
    }

}
