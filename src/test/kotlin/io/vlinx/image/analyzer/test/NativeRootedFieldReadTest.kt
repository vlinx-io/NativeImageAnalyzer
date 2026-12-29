package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.NativeRootedFieldRead
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*
class NativeRootedFieldReadTest {
    private val owner=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")),NativeValueFlow.Encoding.ADDRESS)
    private val code=listOf("mov ecx, dword ptr [rdi + 44]", "test ecx, ecx", "je 6",
        "mov eax, dword ptr [r14 + rcx*8 + 60]", "jmp 7", "nop",
        "mov eax, dword ptr [rdi + 60]", "mov eax, eax", "ret")
    private fun read(lines:List<String>)=NativeRootedFieldRead.scalar(NativeValueFlow.create(lines.mapIndexed{n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))},entryArguments=true)!!,8,"rax",owner)
    @Test fun canonicalRootOrSelfMustUseTheSameScalarSlot() {
        assertEquals(NativeRootedFieldRead.Read(60,4,44),read(code))
        assertNull(read(code.toMutableList().also{it[6]="mov eax, dword ptr [rdi + 64]"}))
    }
    @Test fun wrongNullGuardAndPartialRootLoadsAreRejected() {
        assertNull(read(code.toMutableList().also{it[1]="test edx, edx"}))
        assertNull(read(code.toMutableList().also{it[0]="mov cx, word ptr [rdi + 44]"}))
        assertNull(read(code.toMutableList().also{it[2]="jne 6"}))
    }
}
