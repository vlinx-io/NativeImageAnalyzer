package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeArrayAllocationEffectsTest {
    private fun flow(replacements: Map<Int, String> = emptyMap()): NativeValueFlow {
        val code = mutableListOf(
            "sub rsp, 32", "test edi, edi", "jl 40", "mov rdx, qword ptr [r15 + 40]",
            "mov ebp, edi", "shl rbp, 2", "lea rbp, [rbp + 15]", "and rbp, -8",
            "cmp rbp, 131072", "jae 30", "mov rsi, rbp", "add rsi, rdx",
            "mov qword ptr [r15 + 40], rsi", "mov dword ptr [rdx], eax", "mov dword ptr [rdx + 4], edi",
            "mov rcx, 8", "jmp 20", "nop", "mov qword ptr [rdx + rcx], 0", "lea rcx, [rcx + 8]",
            "cmp rbp, rcx", "ja 18", "add rsp, 32", "ret")
        while (code.size < 41) code.add("nop")
        code[30] = "call 100"; code[31] = "mov rdx, rax"; code[32] = "jmp 22"; code[40] = "call 200"
        replacements.forEach { (at, instruction) -> code[at] = instruction }
        return NativeValueFlow.create(code.mapIndexed { at, s ->
            NativeValueFlow.Instruction(at.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        }, terminatingCalls = setOf(40L))!!
    }
    private fun candidate(f: NativeValueFlow): NativeArrayAllocationRegion.Candidate {
        val fast = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.ThreadLocalLoad(3, 40)), NativeValueFlow.Encoding.ADDRESS)
        val owner = fast.copy(origins = fast.origins + NativeValueFlow.Origin.Call(30, 100))
        val fills = NativeArrayZeroing.prove(f, fast, 4) { at, operand -> NativeScalarEntry.register(f, at, operand, 4) == "rdi" }
        return NativeArrayAllocationRegion.Candidate(1, 22, 14, "rdi", "[I", "rdx", owner, f.region(setOf(1), 22) - 22, fills)
    }
    @Test fun bothAllocationPathsInitializeExactlyOnce() {
        val f = flow(); val c = candidate(f)
        assertEquals(1, c.fills.size)
        assertEquals(setOf(18L, 19L, 20L, 21L), c.fills.single().members)
        assertTrue(NativeArrayAllocationEffects.prove(f, c))
    }
    @Test fun unrelatedMemoryAndCallsAreNotAllocationNoise() {
        for (instruction in listOf("mov dword ptr [r14 + 200], eax", "call 300", "mov dword ptr [rax*4 + 8], eax")) {
            val f = flow(mapOf(13 to instruction))
            assertFalse(NativeArrayAllocationEffects.prove(f, candidate(f)))
        }
    }
    @Test fun skippingInitializationAndRepeatedCommitAreRejected() {
        val missing = flow(mapOf(21 to "jmp 22"))
        assertFalse(NativeArrayAllocationEffects.prove(missing, candidate(missing)))
        val repeated = flow(mapOf(13 to "mov qword ptr [r15 + 40], rsi"))
        assertFalse(NativeArrayAllocationEffects.prove(repeated, candidate(repeated)))
    }
}
