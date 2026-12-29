package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeArrayDimensions
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeArrayDimensionsTest {
    @Test fun entryDimensionsAndCopiedFrameAddressesRetainBothRanks() {
        fun check(vararg code: String): List<String>? {
            val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
                NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
            })!!
            return NativeArrayDimensions.expressions(flow, code.lastIndex.toLong(), 2) { at, operand ->
                io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.register(flow, at, operand, 4)
                    ?.let { mapOf("rdi" to "arg0", "rsi" to "arg1")[it] }
            }
        }
        assertEquals(listOf("arg0", "arg1"), check("lea rax, [rsp + 32]",
            "mov dword ptr [rax], edi", "mov dword ptr [rax + 4], esi", "mov rdx, rax", "call 900"))
        assertEquals(listOf("arg0", "arg1"), check("mov dword ptr [rsp + 8], edi", "mov dword ptr [rsp + 12], esi",
            "call 901", "lea rdx, [rsp + 32]", "mov ecx, dword ptr [rsp + 8]", "mov dword ptr [rdx], ecx",
            "mov esi, dword ptr [rsp + 12]", "mov dword ptr [rdx + 4], esi", "mov qword ptr [rsp + 24], rax", "call 900"))
        val prefix = arrayOf("lea rdx, [rsp + 32]", "mov dword ptr [rdx], edi", "mov dword ptr [rdx + 4], esi")
        for (effect in listOf("mov qword ptr [rsp + 8], rdx", "mov rcx, rdx", "mov word ptr [rdx], 0",
                "mov dword ptr [rax], 0", "mov rsp, rbx", "call 901", "jne 5")) {
            assertNull(check(*prefix, effect, "call 900"), effect)
        }
        assertNull(check("lea rdx, [rsp + 32]", "mov dword ptr [rdx], edi", "call 900"))
    }

    @Test fun elementUsesAreDistinctFromOpaqueIdentityAndHeaderUses() {
        fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' '))
        })!!
        assertTrue(NativeArrayDimensions.hasElementAccess(flow("call 900", "mov edi, dword ptr [rax + 8]"), 0))
        assertFalse(NativeArrayDimensions.hasElementAccess(flow("call 900", "mov edi, dword ptr [rax + 4]"), 0))
        assertFalse(NativeArrayDimensions.hasElementAccess(flow("call 900", "mov rdi, rax", "call 901"), 0))
        assertFalse(NativeArrayDimensions.hasElementAccess(flow("call 900", "call 901", "mov edi, dword ptr [rax + 8]"), 0))
    }

    private fun prove(vararg middle: String, rank: Int = 2): List<Int>? {
        val code = listOf("lea rdx, [rsp + 36]") + middle + "call 900"
        val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' '))
        })!!
        return NativeArrayDimensions.prove(flow, code.lastIndex.toLong(), rank)
    }

    @Test fun completeVectorIncludesInnerDimensionAndSignedValues() {
        assertEquals(listOf(13, 7), prove("mov dword ptr [rdx], 13", "mov dword ptr [rdx + 4], 7", "mov esi, 2"))
        assertEquals(listOf(0, -1), prove("mov dword ptr [rsp + 36], 0", "mov dword ptr [rdx + 4], 0xffffffff"))
    }

    @Test fun missingOrPartialStoresDoNotInventDimensions() {
        assertNull(prove("mov dword ptr [rdx], 13"))
        assertNull(prove("mov dword ptr [rdx], 13", "mov word ptr [rdx + 4], 7"))
        assertNull(prove("mov dword ptr [rdx], 13", "mov dword ptr [rdx + 5], 7"))
    }

    @Test fun pointerEscapeFrameChangesAndUnknownStoresInvalidateProof() {
        val prefix = arrayOf("mov dword ptr [rdx], 13", "mov dword ptr [rdx + 4], 7")
        for (effect in listOf("mov rax, rdx", "mov rsp, rbx", "mov dword ptr [rax], 0", "call 900", "push rax")) {
            assertNull(prove(*prefix, effect), effect)
        }
    }

    @Test fun branchingLifetimeIsNotTreatedAsLinearInitialization() {
        assertNull(prove("mov dword ptr [rdx], 13", "jne 4", "mov dword ptr [rdx + 4], 7"))
    }

    @Test fun truncatedStackAddressesCannotSupplyAVector() {
        val code = listOf("lea edx, [rsp + 36]", "mov dword ptr [rdx], 13", "call 900")
        val flow = NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' '))
        })!!
        assertNull(NativeArrayDimensions.prove(flow, 2, 1))
    }
}
