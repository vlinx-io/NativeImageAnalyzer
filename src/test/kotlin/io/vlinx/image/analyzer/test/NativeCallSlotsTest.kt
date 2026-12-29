package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeCallSlots
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeCallSlotsTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun translatesPhysicalFrameWithoutReorderingTheEmittedSignature() {
        val graph = flow("push rbp", "sub rsp, 32", "movsd xmm1, qword ptr [rsp + 56]",
            "mov eax, dword ptr [rsp + 64]", "add rsp, 32", "pop rbp", "ret")
        assertEquals(linkedMapOf("rsi" to "long", "xmm0" to "float",
            "qword ptr [rsp + 8]" to "double", "dword ptr [rsp + 16]" to "int"),
            NativeCallSlots.arguments(graph, linkedMapOf("rsi" to "long", "xmm0" to "float",
                "qword ptr [rsp + 56]" to "double", "dword ptr [rsp + 64]" to "int")))
    }

    @Test fun ambiguousFramesMissingSlotsAndLocalSpillsAreNotArguments() {
        val slot = mapOf("qword ptr [rsp + 48]" to "double")
        assertNull(NativeCallSlots.arguments(flow("sub rsp, 32", "movsd xmm0, qword ptr [rsp + 48]",
            "add rsp, 8", "movsd xmm1, qword ptr [rsp + 48]", "ret"), slot))
        assertNull(NativeCallSlots.arguments(flow("sub rsp, 64", "movsd xmm0, qword ptr [rsp + 48]", "ret"), slot))
        assertNull(NativeCallSlots.arguments(flow("ret"), slot))
    }

    @Test fun preservesJavaLiteralWidthsAndSpecialFloatingValues() {
        assertEquals("-1", NativeCallSlots.expression("0xffffffff", "int"))
        assertEquals("-2147483648", NativeCallSlots.expression("0x80000000", "int"))
        assertEquals("-9223372036854775808L", NativeCallSlots.expression(Long.MIN_VALUE, "long"))
        assertEquals("(float) (-0.0)", NativeCallSlots.expression(-0.0f, "float"))
        assertEquals("Float.NaN", NativeCallSlots.expression(Float.NaN, "float"))
        assertEquals("Double.NEGATIVE_INFINITY", NativeCallSlots.expression(Double.NEGATIVE_INFINITY, "double"))
        assertEquals("(long) (arg2)", NativeCallSlots.expression("arg2", "long"))
    }
}
