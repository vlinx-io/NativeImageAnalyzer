package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir0.analysis.data.NativeInstanceField
import io.vlinx.image.analyzer.ir1.analysis.NativeInstanceFields
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeInstanceFieldsTest {
    private fun read(vararg code:String): Any? {
        val flow=NativeValueFlow.create(code.mapIndexed { n,s -> NativeValueFlow.Instruction(n.toLong(),1,
            s.substringBefore(' '),s.substringAfter(' ',"")) },entryArguments=true)!!
        val at=code.lastIndex.toLong()
        return NativeInstanceFields.read(flow,mapOf(20L to NativeInstanceFields.Field(20,"count","int")),at,
            code.last().substringAfter(",").trim())
    }
    @Test fun copiedReceiverRetainsTypedFieldRead() {
        assertEquals(NativeInstanceField("count","int"),read("mov rbx, rdi","mov eax, dword ptr [rbx + 20]"))
    }
    @Test fun clobberedUnrelatedAndPartialReceiversAreRejected() {
        assertNull(read("mov rdi, rsi","mov eax, dword ptr [rdi + 20]"))
        assertNull(read("mov ebx, edi","mov eax, dword ptr [rbx + 20]"))
        assertNull(read("mov eax, dword ptr [rsi + 20]"))
        assertNull(read("mov eax, dword ptr [rdi + 24]"))
        assertNull(read("mov ax, word ptr [rdi + 20]"))
    }
}
