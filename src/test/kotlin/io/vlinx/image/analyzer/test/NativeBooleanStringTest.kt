package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeBooleanString
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeBooleanStringTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!
    private fun strings(offset: Long) = mapOf(100L to "false", 200L to "true")[offset]

    @Test fun bothZeroConditionsRetainTheEntryValueAndSelectionDirection() {
        for ((op, nonzero) in listOf("cmove" to true, "cmovne" to false)) {
            val flow = graph("sub rsp, 32", "mov dword ptr [rsp + 8], r8d", "call 900",
                "lea rdi, [r14 + 100]", "lea rsi, [r14 + 200]", "mov r8d, dword ptr [rsp + 8]",
                "test r8d, r8d", "$op rsi, rdi", "call 901", "ret")
            assertEquals(NativeBooleanString.Selection("r8", nonzero), NativeBooleanString.select(flow, 8, "rsi", ::strings))
        }
    }

    @Test fun incomingStackBooleanIsDistinguishedFromAnOverwrittenSlot() {
        val flow = graph("sub rsp, 32", "lea rdi, [r14 + 100]", "lea rsi, [r14 + 200]",
            "mov eax, dword ptr [rsp + 48]", "test eax, eax", "cmove rsi, rdi", "call 901", "ret")
        assertEquals(NativeBooleanString.Selection("dword ptr [rsp + 48]", true), NativeBooleanString.select(flow, 6, "rsi", ::strings))
        val overwritten = graph("sub rsp, 32", "mov dword ptr [rsp + 48], 1", "lea rdi, [r14 + 100]",
            "lea rsi, [r14 + 200]", "mov eax, dword ptr [rsp + 48]", "test eax, eax", "cmove rsi, rdi", "call 901", "ret")
        assertNull(NativeBooleanString.select(overwritten, 7, "rsi", ::strings))
    }

    @Test fun changedFlagsUnprovenStringsAndPostCallValuesRejectRecovery() {
        val changed = graph("lea rdi, [r14 + 100]", "lea rsi, [r14 + 200]", "test r8d, r8d", "add eax, 1", "cmove rsi, rdi", "call 901", "ret")
        assertNull(NativeBooleanString.select(changed, 5, "rsi", ::strings))
        val flow = graph("lea rdi, [r14 + 100]", "lea rsi, [r14 + 200]", "test r8d, r8d", "cmove rsi, rdi", "call 901", "ret")
        assertNull(NativeBooleanString.select(flow, 4, "rsi") { "arbitrary" })
        assertNull(NativeBooleanString.select(flow, 5, "rsi", ::strings))
    }
}
