package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class NativeRepeatedStringsTest {
    private fun graph(vararg code: Pair<String, String>) = NativeValueFlow.create(code.mapIndexed { i, (op, args) ->
        NativeValueFlow.Instruction(i.toLong(), 1, op, args)
    })!!

    @Test fun repeatedStoresPreserveTheUnrelatedSourcePointer() {
        val flow = graph("call" to "100", "mov" to "rsi, rax", "mov" to "ecx, 8",
            "rep stosb" to "byte ptr [rdi], al", "ret" to "")
        assertEquals(setOf(NativeValueFlow.Origin.Call(0, 100)),
            flow.pointer(4, NativeValueFlow.Location.Register("rsi"))?.origins)
    }

    @Test fun repeatedLoadsPreserveTheUnrelatedDestinationPointer() {
        val flow = graph("call" to "100", "mov" to "rdi, rax", "mov" to "ecx, 8",
            "rep lodsq" to "rax, qword ptr [rsi]", "ret" to "")
        assertEquals(setOf(NativeValueFlow.Origin.Call(0, 100)),
            flow.pointer(4, NativeValueFlow.Location.Register("rdi"))?.origins)
    }

    @Test fun zeroFillingDoesNotInventAnExtraEntryArgument() {
        val flow = graph("sub" to "rsp, 16", "mov" to "dword ptr [rsp + 8], edi",
            "mov" to "ecx, edi", "mov" to "rdi, qword ptr [r15 + 40]", "xor" to "eax, eax",
            "rep stosb" to "byte ptr [rdi], al", "mov" to "esi, dword ptr [rsp + 8]",
            "call" to "100", "add" to "rsp, 16", "ret" to "")
        val consumers = mapOf(7L to mapOf("rsi" to "int"))
        assertEquals(mapOf("rdi" to "int"), NativeFloatingParameters.discover(flow, consumers,
            NativeIntegralConsumers.infer(flow, consumers)!!))
    }
}
