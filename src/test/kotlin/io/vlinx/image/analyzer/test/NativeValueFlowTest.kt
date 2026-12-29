package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Encoding
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Origin
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativeValueFlowTest {
    private fun flow(vararg code: String): NativeValueFlow = NativeValueFlow.create(code.mapIndexed { index, text ->
        Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    @Test
    fun pointerCopiesSurviveLoopPhisAndSafepointSpills() {
        val code = arrayOf("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 16], rbx",
            "cmp eax, 0", "je 9", "call 100", "mov rbx, qword ptr [rsp + 16]",
            "mov qword ptr [rsp + 16], rbx", "jmp 2", "ud2", "ret")
        val graph = flow(*code)
        assertEquals(setOf(Origin.ThreadLocalLoad(0, 40)),
            assertNotNull(graph.pointer(9, Location.Register("rbx"))).origins)
        // A truncated copy or a clobbered register on any incoming path is unknown.
        code[5] = "mov ebx, dword ptr [rsp + 16]"
        assertNull(flow(*code).pointer(9, Location.Register("rbx")))
        code[5] = "mov rbx, rdi"
        assertNull(flow(*code).pointer(9, Location.Register("rbx")))
    }

    @Test
    fun headerStoreDoesNotRedefineObjectPointer() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov dword ptr [rbx], edi", "mov rdx, rbx", "call 100")
        val ptr = assertNotNull(flow.pointer(3, Location.Register("rdx")))
        assertEquals(setOf(Origin.ThreadLocalLoad(0, 40)), ptr.origins)
        assertEquals(setOf(0L), flow.reaching(2, Location.Register("rbx")))
    }

    @Test
    fun keepsAllocationAlternativesAcrossSlowPathAndCopies() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "ja 5", "mov dword ptr [rbx], edi", "jmp 7",
            "ud2", "call 100", "mov rbx, rax", "mov dword ptr [rbx + 8], edx", "mov rdx, rbx", "call 200")
        val ptr = assertNotNull(flow.pointer(9, Location.Register("rdx")))
        assertEquals(setOf(Origin.ThreadLocalLoad(0, 40), Origin.Call(5, 100)), ptr.origins)
        val writes = flow.fieldWrites(9, ptr, 8, 4, setOf(0, 5))
        assertEquals(setOf(7L), writes.sites)
        assertTrue(writes.missing.isEmpty())
    }

    @Test
    fun rejectsMissingElementWriteOnOneBranch() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "je 4", "mov dword ptr [rbx + 8], edx",
            "jmp 5", "nop", "call 200")
        val ptr = assertNotNull(flow.pointer(5, Location.Register("rbx")))
        assertTrue(flow.fieldWrites(5, ptr, 8, 4, setOf(0)).missing.isNotEmpty())
    }

    @Test
    fun doesNotConfuseDifferentInstancesWithSameHeader() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov dword ptr [rbx], edi",
            "mov r12, qword ptr [r15 + 40]", "mov dword ptr [r12], edi", "mov dword ptr [r12 + 8], edx", "call 200")
        val ptr = assertNotNull(flow.pointer(5, Location.Register("rbx")))
        assertEquals(emptySet(), flow.fieldWrites(5, ptr, 8, 4, setOf(0)).sites)
    }

    @Test
    fun tracksCompressedReferencesButRejectsTruncatedAddresses() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov rdx, rbx", "sub rdx, r14", "shr rdx, 3",
            "mov ecx, edx", "lea rsi, [r14 + rcx*8]", "mov edi, ebx", "call 200")
        val original = flow.pointer(1, Location.Register("rbx"))
        assertEquals(original, flow.pointer(7, Location.Register("rsi")))
        assertEquals(Encoding.COMPRESSED_REFERENCE, flow.pointer(5, Location.Register("rcx"))?.encoding)
        assertNull(flow.pointer(7, Location.Register("rdi")))
    }

    @Test
    fun callClobbersRegistersButStackCopiesSurvive() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 16], rbx", "call 100",
            "mov r13, qword ptr [rsp + 16]", "call 200")
        assertNull(flow.pointer(4, Location.Register("rbx")))
        assertEquals(flow.pointer(1, Location.Register("rbx")), flow.pointer(4, Location.Register("r13")))
    }

    @Test
    fun rejectsTruncatedAndSegmentRelativeAddresses() {
        assertNull(NativeValueFlow.memory("qword ptr [ebx + 8]"))
        assertNull(NativeValueFlow.memory("qword ptr [rax + ecx*8]"))
        assertNull(NativeValueFlow.memory("qword ptr fs:[rbx + 8]"))
        assertNotNull(NativeValueFlow.memory("qword ptr [rbx + rcx*8 + 8]"))
    }

    @Test
    fun stackAdjustmentInvalidatesEarlierSlots() {
        for (adjustment in listOf("sub rsp, 16", "add rsp, 16", "push rax", "pop rax")) {
            val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 16], rbx",
                adjustment, "mov r13, qword ptr [rsp + 16]", "call 200")
            assertNull(flow.pointer(4, Location.Register("r13")), adjustment)
        }
    }

    @Test
    fun overlappingStackWriteInvalidatesSavedPointer() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 16], rbx",
            "mov dword ptr [rsp + 20], 0", "mov r13, qword ptr [rsp + 16]", "call 200")
        assertNull(flow.pointer(4, Location.Register("r13")))
    }

    @Test
    fun unreachableAlignmentDoesNotInventAnEntryPath() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "jmp 4", "nop", "nop", "mov rdx, rbx", "call 200")
        assertEquals(setOf(Origin.ThreadLocalLoad(0, 40)),
            assertNotNull(flow.pointer(5, Location.Register("rdx"))).origins)
        assertNull(flow.pointer(3, Location.Register("rbx")))
    }

    @Test
    fun unknownEntryAndIndirectEdgesCannotBecomeProofs() {
        val flow = flow("je 3", "mov rbx, qword ptr [r15 + 40]", "jmp 4", "nop", "call 200")
        assertNull(flow.pointer(4, Location.Register("rbx")))
        assertNull(NativeValueFlow.create(listOf(Instruction(0, 1, "jmp", "rax"))))
    }
}
