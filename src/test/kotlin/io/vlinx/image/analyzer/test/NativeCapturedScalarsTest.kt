package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*
class NativeCapturedScalarsTest {
    private fun graph(vararg lines:String) = NativeValueFlow.create(lines.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
    })!!
    @Test fun savedReadSurvivesCallsWithoutRepeatingTheRead() {
        val values = NativeCapturedScalars(graph("mov eax, dword ptr [rdi + 24]", "mov dword ptr [rsp + 8], eax",
            "call 0x100", "mov ecx, dword ptr [rsp + 8]", "ret"))
        val first = assertNotNull(values.capture(0,"eax"))
        assertEquals(first,values.value(4,"ecx"))
        assertNull(values.value(3,"eax"))
    }
    @Test fun partialOverwriteAndArithmeticAreDifferentValues() {
        val values = NativeCapturedScalars(graph("mov eax, dword ptr [rdi + 24]", "mov dword ptr [rsp + 8], eax",
            "mov byte ptr [rsp + 9], 0", "mov ecx, dword ptr [rsp + 8]", "inc eax", "ret"))
        assertNotNull(values.capture(0,"eax"))
        assertNull(values.value(4,"ecx"))
        assertNull(values.value(5,"eax"))
    }
    @Test fun addressTakenFrameNeedsAnAdditionalAliasProof() {
        val values=NativeCapturedScalars(graph("mov eax, dword ptr [rdi + 24]", "mov dword ptr [rsp + 8], eax",
            "lea rdi, [rsp + 8]", "call 0x100", "mov ecx, dword ptr [rsp + 8]", "ret"))
        assertNull(values.capture(0,"eax"))
    }
    @Test fun stackLimitProbeDoesNotExposeSavedScalars() {
        val values = NativeCapturedScalars(graph("lea rbx, [rsp - 104]", "cmp rbx, qword ptr [r15 + 8]",
            "mov rbx, 0", "mov eax, dword ptr [rdi + 24]", "mov dword ptr [rsp + 8], eax",
            "call 0x100", "mov ecx, dword ptr [rsp + 8]", "ret"))
        assertEquals(assertNotNull(values.capture(3, "eax")), values.value(7, "ecx"))
    }
    @Test fun copiedFrameAddressCannotEscapeOnOneBranch() {
        val values = NativeCapturedScalars(graph("lea rbx, [rsp + 8]", "mov rdi, rbx", "cmp rbx, 0",
            "je 5", "mov rdi, 0", "mov rbx, 0", "call 0x100", "mov eax, dword ptr [rcx + 24]", "ret"))
        assertNull(values.capture(7, "eax"))
    }
    @Test fun frameAddressDereferenceIsNotAComparisonOnlyProbe() {
        val values = NativeCapturedScalars(graph("lea rbx, [rsp + 8]", "cmp qword ptr [rbx], 0",
            "mov rbx, 0", "mov eax, dword ptr [rdi + 24]", "ret"))
        assertNull(values.capture(3, "eax"))
    }
    @Test fun establishedFrameAndProvenCallInputsPermitCapture() {
        val values = NativeCapturedScalars(graph("lea rbx, [rsp - 104]", "cmp rbx, qword ptr [r15 + 8]",
            "mov rsp, rbx", "call 0x100", "mov ebx, dword ptr [rdi + 24]",
            "mov dword ptr [rsp + 8], ebx", "call 0x100", "mov ecx, dword ptr [rsp + 8]", "ret"), callInputs = { setOf("rdi") })
        assertEquals(assertNotNull(values.capture(4, "ebx")), values.value(8, "ecx"))
    }
    @Test fun declaredCallInputStillRejectsFrameEscape() {
        val values = NativeCapturedScalars(graph("lea rdi, [rsp + 8]", "call 0x100",
            "mov eax, dword ptr [rcx + 24]", "ret"), callInputs = { setOf("rdi") })
        assertNull(values.capture(2, "eax"))
    }
    @Test fun unusedInputDoesNotProveTheAddressWasOverwritten() {
        val values = NativeCapturedScalars(graph("lea rbx, [rsp + 8]", "call 0x100", "mov rdi, rbx",
            "call 0x200", "mov eax, dword ptr [rcx + 24]", "ret"),
            callInputs = { if (it == 256L) emptySet() else setOf("rdi") })
        assertNull(values.capture(4, "eax"))
    }
    @Test fun changedStackPositionInvalidatesTheSavedValue() {
        val values=NativeCapturedScalars(graph("mov eax, dword ptr [rdi + 24]", "mov dword ptr [rsp + 8], eax",
            "sub rsp, 16", "mov ecx, dword ptr [rsp + 8]", "ret"))
        assertNotNull(values.capture(0,"eax"))
        assertNull(values.value(4,"ecx"))
    }
    @Test fun repeatedReadCannotBecomeOneStaticValue() {
        val values=NativeCapturedScalars(graph("mov eax, dword ptr [rdi + 24]", "test eax, eax", "jne 0", "ret"))
        assertNull(values.capture(0,"eax"))
    }
}
