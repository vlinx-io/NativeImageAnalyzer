package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.NativeBoxedArrayInput
import io.vlinx.image.analyzer.ir1.analysis.NativeFieldRead
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*
class NativeBoxedArrayInputTest {
    private val code=listOf("mov ecx, dword ptr [rsi + 12]", "mov edx, dword ptr [r14 + rcx*8]",
        "shr edx, 5", "cmp edx, 17", "jne 9", "mov eax, dword ptr [r14 + rcx*8 + 12]", "ret", "nop", "nop", "ret")
    private fun input(lines:List<String>,type:String="java.lang.Integer",payload:NativeFieldRead.Read=NativeFieldRead.Read(12,4)):Int? {
        val graph=NativeValueFlow.create(lines.mapIndexed{n,s -> NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))},entryArguments=true)!!
        return NativeBoxedArrayInput.integer(graph,6,"rax",NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rsi")),NativeValueFlow.Encoding.ADDRESS),
            {if(it==17L)type else null},{payload})
    }
    @Test fun nativeGetterLayoutAndTypeGuardIdentifyTheArgument() {
        assertEquals(1,input(code))
        val character=code.toMutableList().also{it[5]="movzx eax, word ptr [r14 + rcx*8 + 14]"}
        assertEquals(1,input(character,"java.lang.Character",NativeFieldRead.Read(14,2)))
        assertNull(input(code,payload=NativeFieldRead.Read(16,4)))
    }
    @Test fun wrongWrapperNullGuardAndArrayOriginAreRejected() {
        assertNull(input(code,"java.lang.Short"))
        assertNull(input(code.toMutableList().also{it[4]="je 9"}))
        assertNull(input(code.toMutableList().also{it[0]="mov ecx, dword ptr [rdi + 12]"}))
        assertNull(input(code.toMutableList().also{it[2]="shr edx, 3"}))
    }
}
