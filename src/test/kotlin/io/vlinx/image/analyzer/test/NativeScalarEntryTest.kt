package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeScalarEntryTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun copiesAndSpillsPreserveTheNegatedIntegerWidth() {
        val narrow = graph("sub rsp, 32", "mov dword ptr [rsp + 8], esi", "mov eax, dword ptr [rsp + 8]", "neg eax", "ret")
        assertTrue(NativeScalarEntry.hasNegation(narrow, "rsi", 4))
        assertFalse(NativeScalarEntry.hasNegation(narrow, "rsi", 8))
        val wide = graph("mov rdx, rsi", "neg rdx", "ret")
        assertTrue(NativeScalarEntry.hasNegation(wide, "rsi", 8))
        assertFalse(NativeScalarEntry.hasNegation(wide, "rsi", 4))
    }

    @Test fun truncationConstantsAndCallsCannotProveAWideInput() {
        for (code in listOf(arrayOf("mov eax, esi", "neg rax", "ret"),
            arrayOf("mov rax, 99", "neg rax", "ret"),
            arrayOf("call 100", "mov rax, rsi", "neg rax", "ret"),
            arrayOf("lea rax, [rsi + 8]", "neg rax", "ret"))) {
            assertFalse(NativeScalarEntry.hasNegation(graph(*code), "rsi", 8))
        }
    }

    @Test fun mergedDifferentInputsCannotNameOneEntryArgument() {
        val flow = graph("test edi, edi", "je 4", "mov rax, rsi", "jmp 5", "mov rax, rdx", "neg rax", "ret")
        assertFalse(NativeScalarEntry.hasNegation(flow, "rsi", 8))
    }
}
