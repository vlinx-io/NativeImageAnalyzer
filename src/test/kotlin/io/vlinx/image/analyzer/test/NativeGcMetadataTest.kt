package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeGcMetadata
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NativeGcMetadataTest {
    private fun flow(test: String): NativeValueFlow {
        val code = listOf("mov rbx, qword ptr [r15 + 40]", "mov edi, dword ptr [rbx]", test, "jne 13",
            "mov rdi, rbx", "and rdi, -524288", "lea rax, [rdi + 2096]", "mov rdx, rbx",
            "sub rdx, rax", "shr rdx, 9", "mov byte ptr [rdi + rdx + 48], 0", "jmp 15", "nop",
            "mov rdx, rbx", "mov byte ptr [rdx - 8], 0", "ret")
        return NativeValueFlow.create(code.mapIndexed { index, text ->
            NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        })!!
    }

    @Test
    fun bothCardLayoutsRequireTheObjectHeaderGuard() {
        val flow = flow("test edi, 1")
        val owner = assertNotNull(flow.pointer(2, NativeValueFlow.Location.Register("rbx")))
        val metadata = NativeGcMetadata(flow)
        assertTrue(metadata.isCardWrite(10, owner, 16))
        assertTrue(metadata.isCardWrite(14, owner, 16))
    }

    @Test
    fun similarArithmeticWithoutAHeaderGuardIsNotGcMetadata() {
        val flow = flow("test esi, 1")
        val owner = assertNotNull(flow.pointer(2, NativeValueFlow.Location.Register("rbx")))
        val metadata = NativeGcMetadata(flow)
        assertFalse(metadata.isCardWrite(10, owner, 16))
        assertFalse(metadata.isCardWrite(14, owner, 16))
    }
    @Test
    fun independentAlignedAllocationProofStillRequiresCardArithmetic() {
        val flow = flow("test esi, 1")
        val owner = assertNotNull(flow.pointer(2, NativeValueFlow.Location.Register("rbx")))
        val metadata = NativeGcMetadata(flow)
        assertTrue(metadata.isCardWrite(10, owner, 16, knownAligned = true))
        assertFalse(metadata.isCardWrite(14, owner, 16, knownAligned = true))
        assertFalse(metadata.isCardWrite(9, owner, 16, knownAligned = true))
    }

}
