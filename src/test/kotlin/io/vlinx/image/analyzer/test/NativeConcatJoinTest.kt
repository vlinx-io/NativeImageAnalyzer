package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeConcatJoin
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeConcatJoinTest {
    private val code = listOf("mov qword ptr [rsp + 16], rdi", "mov esi, dword ptr [rdi + 4]",
        "cmp dword ptr [r14 + rsi*8 + 4], 0", "je 9", "mov rdx, qword ptr [rsp + 16]",
        "call 99", "call 98", "jmp 11", "nop", "call 97", "jmp 11", "ret")
    private fun matches(code: List<String>): Boolean {
        val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        }, entryArguments = true)!!
        return NativeConcatJoin.emptyCopy(flow, 9, 5)
    }
    private fun changed(index: Int, text: String) = code.toMutableList().also { it[index] = text }

    @Test fun emptyStringGuardConnectsTheSameOperandThroughSpills() {
        assertTrue(matches(code))
    }

    @Test fun oppositeGuardAndBypassPathsAreRejected() {
        assertFalse(matches(changed(3, "jne 9")))
        assertFalse(matches(changed(7, "jmp 9")))
        assertFalse(matches(changed(3, "je 4")))
    }

    @Test fun differentFieldsLengthsAndOperandDefinitionsAreRejected() {
        assertFalse(matches(changed(1, "mov esi, dword ptr [rdi + 8]")))
        assertFalse(matches(changed(2, "cmp dword ptr [r14 + rsi*8 + 4], 1")))
        assertFalse(matches(changed(4, "mov rdx, rbx")))
        assertFalse(matches(changed(4, "call 96")))
        assertFalse(matches(changed(4, "mov edx, dword ptr [rsp + 16]")))
    }
    @Test fun compressedStringIdentityMustMatchTheDecodedConcatOperand() {
        val compressed = listOf("mov eax, dword ptr [rdi + 8]", "mov dword ptr [rsp + 24], eax",
            "lea rdx, [r14 + rax*8]", "mov qword ptr [rsp + 16], rdx",
            "mov ecx, dword ptr [rsp + 24]", "mov esi, dword ptr [r14 + rcx*8 + 4]",
            "cmp dword ptr [r14 + rsi*8 + 4], 0", "je 12", "mov rdx, qword ptr [rsp + 16]",
            "call 99", "jmp 13", "nop", "call 97", "ret")
        fun prove(code: List<String>): Boolean {
            val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
                NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
            }, entryArguments = true)!!
            return NativeConcatJoin.emptyCopy(flow, 12, 9)
        }
        assertTrue(prove(compressed))
        assertFalse(prove(compressed.toMutableList().also { it[2] = "lea rdx, [r14 + rax*4]" }))
        assertFalse(prove(compressed.toMutableList().also { it[4] = "mov ecx, dword ptr [rdi + 12]" }))
    }
}
