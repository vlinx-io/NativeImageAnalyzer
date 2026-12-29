package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeHeapArraycopySource
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeHeapArraycopySourceTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { index, text ->
        NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    @Test fun spillsAndCopiesRetainTheObjectAtTheUse() {
        val flow = flow("lea rbx, [r14 + 0x230]", "mov qword ptr [rsp + 16], rbx", "call 99",
            "mov rax, qword ptr [rsp + 16]", "mov rcx, rax", "xor eax, eax", "lea rdi, [rcx + 8]",
            "mov qword ptr [rsp + 32], rdi", "mov r8, qword ptr [rsp + 32]", "call 99", "xor r8d, r8d", "ret")
        assertEquals(0x230L, NativeHeapArraycopySource.offset(flow, 9, "r8"))
        assertNull(NativeHeapArraycopySource.offset(flow, 11, "r8"))
    }

    @Test fun joinsMustAgreeAndCannotHaveAnUndefinedPredecessor() {
        val ambiguous = flow("lea rcx, [r14 + 0x230]", "test eax, eax", "je 4",
            "lea rcx, [r14 + 0x440]", "lea rdi, [rcx + 8]", "call 99", "ret")
        assertNull(NativeHeapArraycopySource.offset(ambiguous, 5, "rdi"))
        val same = flow("lea rcx, [r14 + 0x230]", "test eax, eax", "je 4",
            "lea rcx, [r14 + 0x230]", "lea rdi, [rcx + 8]", "call 99", "ret")
        assertEquals(0x230L, NativeHeapArraycopySource.offset(same, 5, "rdi"))
        val undefined = flow("test eax, eax", "je 3", "lea rcx, [r14 + 0x230]", "lea rdi, [rcx + 8]", "call 99", "ret")
        assertNull(NativeHeapArraycopySource.offset(undefined, 4, "rdi"))
    }

    @Test fun wrongOffsetsTruncatedPointersAndCallClobbersAreRejected() {
        for (setup in listOf("mov ecx, eax", "mov rcx, rax")) {
            val flow = flow("lea rax, [r14 + 0x230]", setup, "lea rdi, [rcx + 8]", "call 99", "ret")
            if (setup.startsWith("mov ecx")) assertNull(NativeHeapArraycopySource.offset(flow, 3, "rdi"))
            assertNull(NativeHeapArraycopySource.offset(flow, 4, "rdi"))
        }
        val wrongOffset = flow("lea rcx, [r14 + 0x230]", "lea rdi, [rcx + 4]", "call 99", "ret")
        assertNull(NativeHeapArraycopySource.offset(wrongOffset, 2, "rdi"))
    }

    @Test fun loadingArrayContentsIsNotTakingTheElementAddress() {
        val load = flow("lea rcx, [r14 + 0x230]", "mov rdi, qword ptr [rcx + 8]", "call 99", "ret")
        assertNull(NativeHeapArraycopySource.offset(load, 2, "rdi"))
    }
}
