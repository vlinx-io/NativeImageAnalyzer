package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeMainString
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeMainStringTest {
    private fun graph(lines: List<String>) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) },entryArguments=true)!!
    @Test fun backingArrayMustBelongToTheTypedEntryElement() {
        val lines = listOf("mov eax, dword ptr [rdi + 12]", "mov ecx, eax", "mov edi, dword ptr [r14 + rcx*8 + 4]",
            "lea rdx, [r14 + rdi*8]", "ret")
        val strings=NativeMainString(graph(lines));val bytes=strings.bytes(4,"rdx")!!
        assertEquals(1L, bytes.input.index)
        assertTrue(strings.stableAt(bytes.input,4))
        assertNull(NativeMainString(graph(lines.toMutableList().also { it[0]="mov eax, dword ptr [rsi + 12]" })).bytes(4,"rdx"))
        assertNull(NativeMainString(graph(lines.toMutableList().also { it[2]="mov edi, dword ptr [r14 + rcx*8 + 8]" })).bytes(4,"rdx"))
    }
    @Test fun arrayMutationAndUnknownCallsPreventRereadingAnArgument() {
        for (middle in listOf("mov dword ptr [rdi + 12], 0", "call 100")) {
            val f=NativeMainString(graph(listOf("mov eax, dword ptr [rdi + 12]",middle,"ret")))
            assertFalse(f.stableAt(f.input(1,"eax")!!,2))
        }
    }
}
