package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeCaughtValue
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeCaughtValueTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun handlerEntryRaxIsNotTheOrdinaryCallReturn() {
        val code=listOf("call 100","ret","mov qword ptr [rsp + 8], rax","call 200", "mov rsi, qword ptr [rsp + 8]", "call 300","ret")
        val flow=assertNotNull(NativeCaughtValue.flow(graph(code),2))
        assertTrue(NativeCaughtValue.isCaught(flow,5,"rsi"))
        assertFalse(NativeCaughtValue.isCaught(flow,5,"rax"))
        val changed=code.toMutableList().also { it[4]="mov esi, dword ptr [rsp + 8]" }
        assertFalse(NativeCaughtValue.isCaught(assertNotNull(NativeCaughtValue.flow(graph(changed),2)),5,"rsi"))
    }
    @Test fun backwardsHandlerDependenciesCannotBeSilentlyDropped() {
        assertNull(NativeCaughtValue.flow(graph(listOf("nop","ret","jmp 0")),2))
    }
}
