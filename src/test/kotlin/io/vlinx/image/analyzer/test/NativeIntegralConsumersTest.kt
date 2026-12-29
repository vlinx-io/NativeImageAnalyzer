package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeFloatingParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeIntegralConsumers
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeIntegralConsumersTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun mixedBanksAndIncomingIntegerStackCopiesReachTypedConsumers() {
        val flow = graph("sub rsp, 32", "mov dword ptr [rsp + 8], edi", "movsd qword ptr [rsp + 16], xmm0",
            "mov esi, dword ptr [rsp + 8]", "call 100", "mov esi, dword ptr [rsp + 0x30]", "call 100", "ret")
        val calls = mapOf(4L to mapOf("rsi" to "int"), 6L to mapOf("rsi" to "int"))
        val integral = NativeIntegralConsumers.infer(flow, calls)!!
        assertEquals(mapOf("rdi" to "int", "dword ptr [rsp + 48]" to "int"), integral)
        assertEquals(mapOf("rdi" to "int", "xmm0" to "double", "dword ptr [rsp + 48]" to "int"),
            NativeFloatingParameters.discover(flow, calls, integral))
    }

    @Test fun savedFullWidthZeroTestProvidesANativeIntegerInput() {
        val flow = graph("sub rsp, 32", "mov dword ptr [rsp + 8], r8d", "call 100",
            "mov eax, dword ptr [rsp + 8]", "test eax, eax", "ret")
        val integral = NativeIntegralConsumers.infer(flow, emptyMap())!!
        assertEquals(mapOf("r8" to "int"), integral)
        assertEquals(integral, NativeFloatingParameters.discover(flow, emptyMap(), integral))
        val pointer = graph("test edi, edi", "mov eax, dword ptr [rdi]", "ret")
        assertNull(NativeFloatingParameters.discover(pointer, emptyMap(), NativeIntegralConsumers.infer(pointer, emptyMap())!!))
        assertEquals(emptyMap(), NativeIntegralConsumers.infer(graph("test dil, dil", "ret"), emptyMap()))
    }

    @Test fun savedComparisonInputSurvivesCallsButPointerAndPartialUsesAreRejected() {
        val flow = graph("sub rsp, 32", "mov dword ptr [rsp + 8], edi", "call 100",
            "mov ecx, dword ptr [rsp + 8]", "xor eax, eax", "cmp eax, ecx", "ret")
        val integral = NativeIntegralConsumers.infer(flow, emptyMap())!!
        assertEquals(mapOf("rdi" to "int"), integral)
        assertEquals(integral, NativeFloatingParameters.discover(flow, emptyMap(), integral))
        val pointer = graph("cmp edi, 0", "mov eax, dword ptr [rdi]", "ret")
        assertNull(NativeFloatingParameters.discover(pointer, emptyMap(), NativeIntegralConsumers.infer(pointer, emptyMap())!!))
        assertEquals(emptyMap(), NativeIntegralConsumers.infer(graph("cmp di, 3", "ret"), emptyMap()))
        assertEquals(emptyMap(), NativeIntegralConsumers.infer(graph("mov edi, 3", "cmp edi, 0", "ret"), emptyMap()))
    }

    @Test fun overwrittenStackAndConflictingWidthsAreNotInputProofs() {
        val local = graph("sub rsp, 32", "mov dword ptr [rsp + 48], 7", "mov esi, dword ptr [rsp + 48]", "call 100", "ret")
        assertEquals(emptyMap(), NativeIntegralConsumers.infer(local, mapOf(3L to mapOf("rsi" to "int"))))
        val mixed = graph("mov rax, rsi", "call 100", "mov rdi, rax", "call 101", "ret")
        assertNull(NativeFloatingParameters.discover(mixed, emptyMap(), mapOf("rsi" to "int")))
    }

    @Test fun optimizedAwayInputKeepsItsCompleteLocalSpillWidth() {
        val flow = graph("sub rsp, 40", "mov dword ptr [rsp + 36], edi", "call 100", "add rsp, 40", "ret")
        val integral = NativeIntegralConsumers.infer(flow, emptyMap())!!
        assertEquals(mapOf("rdi" to "int"), integral)
        assertEquals(integral, NativeFloatingParameters.discover(flow, emptyMap(), integral))
        for (store in listOf("mov word ptr [rsp + 8], di", "mov qword ptr [rsp + 8], rdi",
                "mov dword ptr [rsp + 48], edi")) {
            assertEquals(emptyMap(), NativeIntegralConsumers.infer(graph("sub rsp, 32", store, "ret"), emptyMap()))
        }
        val pointer = graph("sub rsp, 32", "mov dword ptr [rsp + 8], edi", "mov eax, dword ptr [rdi]", "ret")
        assertNull(NativeFloatingParameters.discover(pointer, emptyMap(), NativeIntegralConsumers.infer(pointer, emptyMap())!!))
    }

    @Test fun aTypedUseDoesNotAuthorizePointerReadsOrUnprovenArguments() {
        val pointer = graph("mov eax, dword ptr [rdi]", "mov esi, edi", "call 100", "ret")
        val calls = mapOf(2L to mapOf("rsi" to "int"))
        assertNull(NativeFloatingParameters.discover(pointer, calls, NativeIntegralConsumers.infer(pointer, calls)!!))
        val missing = graph("mov eax, edx", "mov esi, edi", "call 100", "ret")
        assertNull(NativeFloatingParameters.discover(missing, calls, NativeIntegralConsumers.infer(missing, calls)!!))
    }
}
