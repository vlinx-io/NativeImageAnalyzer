package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativePrivateConstruction
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativePrivateConstructionTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
    @Test fun privateInitializationDoesNotAuthorizeOtherHeapWritesOrCalls() {
        val lines=listOf("mov rax, qword ptr [r15 + 72]", "lea rcx, [rax + 48]",
            "mov qword ptr [r15 + 72], rcx", "mov qword ptr [rax + 8], 0", "mov rdi, rax", "call 100", "ret")
        fun prove(code:List<String>):Boolean {
            val flow=graph(code)
            val owner=flow.pointer(3,NativeValueFlow.Location.Register("rax"))!!
            return NativePrivateConstruction.prove(flow,0,5,listOf(owner),{false})
        }
        assertTrue(prove(lines))
        for (write in listOf("mov qword ptr [r14 + 160], rax", "mov qword ptr [rax + 48], 0",
                "mov qword ptr [r15 + 80], rax", "call 300", "jmp 3"))
            assertFalse(prove(lines.toMutableList().also { it[3]=write }),write)
    }
}
