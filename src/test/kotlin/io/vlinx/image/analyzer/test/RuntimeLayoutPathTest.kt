package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.RuntimeLayoutPath as P
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class RuntimeLayoutPathTest {
    @Test fun hybridFieldsEndAtTheInlineArrayBase() {
        assertEquals(128, io.vlinx.image.analyzer.core.Hubs.fixedFieldsSizeForLayout(0xc0008003.toInt()))
        assertEquals(176, io.vlinx.image.analyzer.core.Hubs.fixedFieldsSizeForLayout(0x8000b002.toInt()))
        assertEquals(40, io.vlinx.image.analyzer.core.Hubs.fixedFieldsSizeForLayout(40))
        for (encoding in listOf(0, 1, 2, 3, 0xa0000802.toInt(), 0xe0000800.toInt(), 0xc0000003.toInt(), 0xc0008008.toInt()))
            assertNull(io.vlinx.image.analyzer.core.Hubs.fixedFieldsSizeForLayout(encoding))
    }
    private fun path(vararg code: String) = P.read(code.mapIndexed { i, text ->
        NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    }.associateBy { it.address })

    @Test fun fieldsFollowCopiesAndCompressedReferencesWithoutFixedOffsets() {
        val p = assertNotNull(path("mov eax, dword ptr [rdi + 104]", "test eax, eax", "je 900",
            "mov ecx, eax", "lea rdx, [r14 + rcx*8]", "mov eax, dword ptr [rdx + 12]", "ret"))
        val metadata = (P.reg("rdi") + P.constant(104)).load(4)
        val expected = (P.reg("r14") + metadata.times(8) + P.constant(12)).load(4)
        assertEquals(expected, p.registers["rax"])
    }

    @Test fun writerOffsetsAreRelativeToTheReturnedInteriorPointer() {
        val p = assertNotNull(path("mov eax, dword ptr [r14 + 400]", "lea rax, [r14 + rax*8]",
            "sub rax, r14", "je 900", "add rax, r14", "mov ecx, dword ptr [r14 + 520]",
            "lea rcx, [r14 + rcx*8]", "sub rcx, r14", "je 900", "add rcx, r14",
            "mov qword ptr [rax + 240], rcx", "lea rdx, [rax + 160]", "mov rax, rdx", "ret"))
        val store = p.stores.single()
        assertEquals(P.constant(80), store.address + assertNotNull(p.registers["rax"]).times(-1))
        assertEquals(P.reg("r14") + (P.reg("r14") + P.constant(520)).load(4).times(8), store.value)
    }

    @Test fun unknownWritesAndNarrowPointerCopiesInvalidateTheLayoutValue() {
        assertNull(assertNotNull(path("mov ecx, edi", "mov rax, qword ptr [rcx + 8]", "ret")).registers["rax"])
        assertNull(assertNotNull(path("mov rax, rdi", "xor eax, eax", "mov rcx, qword ptr [rax + 8]", "ret")).registers["rcx"])
        assertNull(assertNotNull(path("mov rax, rdi", "cmove rax, rsi", "ret")).registers["rax"])
    }

    @Test fun callsAndUnconditionalTransfersStopTheWitness() {
        for (end in listOf("call 100", "jmp 100", "ret", "ud2")) {
            val p = assertNotNull(path("mov rax, rdi", end, "mov rax, rsi", "ret"))
            assertEquals(P.reg("rdi"), p.registers["rax"])
            assertEquals(end.substringBefore(' '), p.terminal.op)
        }
        assertNull(path("jz rax", "ret"))
    }
}
