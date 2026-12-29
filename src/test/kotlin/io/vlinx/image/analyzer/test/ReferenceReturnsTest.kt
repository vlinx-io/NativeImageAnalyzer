package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReferenceReturnsTest {
    private fun graph(code: List<String>): SsaFunction {
        val instructions = code.mapIndexed { i, s -> NativeValueFlow.Instruction(i.toLong(), 1,
            s.substringBefore(' '), s.substringAfter(' ', "")) }
        val flow = NativeValueFlow.create(instructions,
            terminatingCalls = instructions.filter { it.operands == "999" }.map { it.address }.toSet())!!
        return SsaBuilder(flow).build().also { assertEquals(emptyList(), it.unsupported) }
    }
    private val checked = listOf("call 100", "cmp rax, r14", "je 10", "mov edi, dword ptr [rax]",
        "shr edi, 5", "movzx edi, word ptr [r14 + rdi*8 + 10]", "lea edi, [rdi - 609]",
        "cmp edi, 4", "jae 12", "ret", "mov rax, r14", "jmp 9", "call 999", "int3")

    private fun type(methods: Map<Long, SsaFunction>, start: Long = 1) = ReferenceReturns.type(start, methods::get,
        { slot, first, count -> if (slot == 10L && first == 609 && count == 4) "api.Context" else null },
        { it.distinct().singleOrNull() })

    @Test fun guardedNullableReturnAndSpilledForwardingHaveProvedBounds() {
        val callee = graph(checked)
        assertEquals("api.Context", type(mapOf(1L to callee)))
        val caller = graph(listOf("sub rsp, 24", "call 2", "mov qword ptr [rsp + 8], rax",
            "call 777", "mov rax, qword ptr [rsp + 8]", "add rsp, 24", "ret"))
        assertEquals("api.Context", type(mapOf(1L to caller, 2L to callee)))
    }

    @Test fun failingOrBypassedGuardsAndDifferentReturnedValuesAreNotProof() {
        for (replacement in listOf(8 to "jb 12", 8 to "jae 9", 3 to "mov edi, dword ptr [rsi]",
            10 to "mov rax, rdx", 10 to "xor eax, eax")) {
            val code = checked.toMutableList().also { it[replacement.first] = replacement.second }
            assertNull(type(mapOf(1L to graph(code))), replacement.toString())
        }
    }

    @Test fun malformedTypeChecksDoNotEstablishAReference() {
        for ((index, text) in listOf(4 to "shr edi, 4", 5 to "movzx edi, byte ptr [r14 + rdi*8 + 10]",
            5 to "movsx edi, word ptr [r14 + rdi*8 + 10]", 6 to "lea edi, [rdi - 608]",
            7 to "cmp edi, 5", 3 to "mov di, word ptr [rax]")) {
            val code = checked.toMutableList().also { it[index] = text }
            assertNull(type(mapOf(1L to graph(code))), text)
        }
    }

    @Test fun unknownForwardingCyclesNullOnlyAndLoopGuardsRemainUnknown() {
        assertNull(type(mapOf(1L to graph(listOf("call 2", "ret")))))
        assertNull(type(mapOf(1L to graph(listOf("call 1", "ret")))))
        assertNull(type(mapOf(1L to graph(listOf("mov rax, r14", "ret")))))
        val loop = checked.toMutableList().also { it[10] = "jmp 0" }
        assertNull(type(mapOf(1L to graph(loop))))
    }

    @Test fun independentlyProvedAllocationReturnFlowsThroughSpillsAndWrappers() {
        val wrapper = graph(listOf("sub rsp, 24", "call 2", "mov qword ptr [rsp + 8], rax",
            "call 777", "mov rax, qword ptr [rsp + 8]", "add rsp, 24", "ret"))
        assertEquals("app.Bean", ReferenceReturns.type(1, { if (it == 1L) wrapper else null },
            { _,_,_ -> null }, { it.distinct().singleOrNull() }, { if (it == 2L) "app.Bean" else null }))
    }

    @Test fun oneTypedAllocationDoesNotProveAnAlternativeUntypedReturn() {
        val wrapper = graph(listOf("test edi, edi", "je 4", "call 2", "ret", "call 3", "ret"))
        assertNull(ReferenceReturns.type(1, { if (it == 1L) wrapper else null },
            { _,_,_ -> null }, { it.distinct().singleOrNull() }, { if (it == 2L) "app.Bean" else null }))
    }
}
