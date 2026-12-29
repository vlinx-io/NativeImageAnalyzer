package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeLoopCarriedScalarTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
    })!!
    @Test fun exitSpillAndLaterReloadKeepTheFinalCounter() {
        val flow=graph(listOf("mov eax, 1","inc eax","cmp eax, 10","jl 1","mov dword ptr [rsp + 8], eax",
            "mov ecx, dword ptr [rsp + 8]","ret"))
        val proof=NativeLoopCarriedScalar(flow)
        assertTrue(proof.dependsOnLoop(4,"eax"))
        assertTrue(proof.dependsOnLoop(5,"dword ptr [rsp + 8]"))
        assertTrue(proof.dependsOnLoop(6,"ecx"))
    }
    @Test fun nonCyclicArithmeticAndOverwritesAreNotLoopValues() {
        val flow=graph(listOf("mov eax, 1","inc eax","mov ecx, eax","mov eax, 7","ret"))
        assertFalse(NativeLoopCarriedScalar(flow).dependsOnLoop(2,"eax"))
        val loop=graph(listOf("mov eax, 1","inc eax","cmp eax, 10","jl 1","mov eax, 7","ret"))
        assertFalse(NativeLoopCarriedScalar(loop).dependsOnLoop(5,"eax"))
    }
}
