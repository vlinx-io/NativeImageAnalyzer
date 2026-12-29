package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeLiteralPrint
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeLiteralPrintTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n, s ->
        NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', "")) })!!
    @Test fun loopSpillsRetainTheActualReceiverAndString() {
        val lines = listOf("lea rax, [r14 + 512]", "lea rcx, [r14 + 768]", "mov qword ptr [rsp + 8], rax",
            "mov qword ptr [rsp + 16], rcx", "mov rdi, rax", "mov rsi, rcx", "call 100",
            "mov rax, qword ptr [rsp + 8]", "mov rcx, qword ptr [rsp + 16]", "jmp 4")
        fun type(at: Long) = if (at == 512L) "java.io.PrintStream" else "java.lang.String"
        assertEquals(NativeLiteralPrint.Arguments(512, 768), NativeLiteralPrint.prove(graph(lines), 6, ::type))
        assertNull(NativeLiteralPrint.prove(graph(lines.toMutableList().also { it[8] = "mov rcx, rdx" }), 6, ::type))
        assertNull(NativeLiteralPrint.prove(graph(lines), 6) { "java.lang.Object" })
    }    @Test fun receiverProofDoesNotRequireTheMessageToBeAnImageLiteral() {
        val flow = graph(listOf("lea rdi, [r14 + 512]", "mov rsi, rax", "call 100", "ret"))
        assertEquals(512L, NativeLiteralPrint.receiver(flow, 2) { "java.io.PrintStream" })
        assertNull(NativeLiteralPrint.prove(flow, 2) { "java.io.PrintStream" })
        assertNull(NativeLiteralPrint.receiver(flow, 3) { "java.io.PrintStream" })
        assertNull(NativeLiteralPrint.receiver(flow, 2) { "java.lang.Object" })
    }

}
