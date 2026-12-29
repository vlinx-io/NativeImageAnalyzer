package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationLifetime
import io.vlinx.image.analyzer.ir1.analysis.NativeMemoryDisjoint
import io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NativeValueProofTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { index, text ->
        NativeValueFlow.Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    private fun unusedAfterCall(call: Long, vararg code: String): Boolean =
        NativeAllocationLifetime(flow(*code)).noReadAfter(call,
            setOf(NativeValueFlow.Origin.ThreadLocalLoad(0, 40)))

    @Test fun vectorRegisterSpillsAreLocalButIncomingVectorLoadsAreReads() {
        assertEquals(emptySet(), NativeAllocationLifetime.callerStackReads(flow(
            "sub rsp, 32", "movdqu xmmword ptr [rsp], xmm0", "movdqu xmm0, xmmword ptr [rsp]", "add rsp, 32", "ret")))
        assertEquals(setOf(NativeValueFlow.Location.Stack(8,16)), NativeAllocationLifetime.callerStackReads(flow(
            "movdqu xmm0, xmmword ptr [rsp + 16]", "ret")))
    }

    @Test
    fun fullWidthSpillCanCarryAnArgumentAcrossRegisterClobbers() {
        val code = listOf("movsd xmm1, qword ptr [rax + 8]", "movsd qword ptr [rsp + 16], xmm1",
            "movsd xmm0, qword ptr [rsp + 16]", "movsd qword ptr [rbx + 8], xmm0", "call 0x100", "nop", "call 0x200", "ret")
        val scalar = NativeScalarFlow(flow(*code.toTypedArray()))
        assertTrue(scalar.sameBits(3, "xmm0", 6, "qword ptr [rsp + 16]"))
        assertFalse(scalar.sameBits(3, "xmm0", 6, "xmm0"))
        val overwritten = code.toMutableList().also { it[5] = "mov dword ptr [rsp + 16], 0" }
        assertFalse(NativeScalarFlow(flow(*overwritten.toTypedArray())).sameBits(3, "xmm0", 6, "qword ptr [rsp + 16]"))
    }

    @Test
    fun nonreturningCallCannotBypassAConstantDefinition() {
        val code = flow("test eax, eax", "je 4", "lea rdi, [r14 + 16]", "jmp 6", "call 0x100", "jmp 6", "mov rax, rdi", "ret")
        assertEquals(null, code.pointer(6, NativeValueFlow.Location.Register("rdi")))
        val body = assertNotNull(NativeValueFlow.create(code.instructions.values.toList(), terminatingCalls = setOf(4)))
        assertEquals(setOf(NativeValueFlow.Origin.ImageObject(16)),
            assertNotNull(body.pointer(6, NativeValueFlow.Location.Register("rdi"))).origins)
    }

    @Test
    fun nonreturningCallStillTransfersToItsExceptionHandler() {
        val code = flow("lea rdi, [r14 + 16]", "call 0x100", "ret", "mov rax, rsi", "ret")
        val body = assertNotNull(NativeValueFlow.create(code.instructions.values.toList(),
            exceptionTargets = mapOf(1L to setOf(3L)), terminatingCalls = setOf(1)))
        assertEquals(setOf(3L), body.successors[1L]?.toSet())
        assertEquals(null, body.pointer(3, NativeValueFlow.Location.Register("rdi")))
    }

    @Test
    fun alignmentNopDoesNotReadAnObjectPayload() {
        val body = flow("mov rax, qword ptr [r15 + 40]", "nop dword ptr [rax + rax + 8]", "call 0x100", "ret")
        val pointer = assertNotNull(body.pointer(1, NativeValueFlow.Location.Register("rax")))
        assertTrue(NativeAllocationLifetime(body).noPayloadRead(setOf(0), 2, pointer))
    }

    @Test
    fun wideHeaderReadAlsoReadsThePayload() {
        val body = flow("mov rbx, qword ptr [r15 + 40]", "mov rax, qword ptr [rbx]", "call 0x100", "ret")
        val pointer = assertNotNull(body.pointer(1, NativeValueFlow.Location.Register("rbx")))
        assertFalse(NativeAllocationLifetime(body).noPayloadRead(setOf(0), 2, pointer))
    }

    @Test
    fun exceptionHandlerRetainsSavedObjectButNotNormalReturnValue() {
        val code = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx", "call 0x100",
            "ret", "mov rax, qword ptr [rsp + 8]", "ret")
        val body = assertNotNull(NativeValueFlow.create(code.instructions.values.toList(), exceptionTargets = mapOf(2L to setOf(4L))))
        assertNotNull(body.pointer(3, NativeValueFlow.Location.Register("rax")))
        assertEquals(null, body.pointer(4, NativeValueFlow.Location.Register("rax")))
        assertFalse(NativeAllocationLifetime(body).noReadAfter(2,
            setOf(NativeValueFlow.Origin.ThreadLocalLoad(0, 40))))
    }

    @Test
    fun exceptionHandlerCanOverwriteAnOldSpill() {
        val code = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx", "call 0x100",
            "ret", "mov qword ptr [rsp + 8], 0", "mov rax, qword ptr [rsp + 8]", "ret")
        val body = assertNotNull(NativeValueFlow.create(code.instructions.values.toList(), exceptionTargets = mapOf(2L to setOf(4L))))
        assertTrue(NativeAllocationLifetime(body).noReadAfter(2,
            setOf(NativeValueFlow.Origin.ThreadLocalLoad(0, 40))))
    }

    @Test
    fun missingExceptionHandlerPreventsAProof() {
        assertEquals(null, NativeValueFlow.create(flow("call 0x100", "ret").instructions.values.toList(),
            exceptionTargets = mapOf(0L to setOf(100L))))
    }

    @Test
    fun floatingPayloadStoresAreNotReads() {
        for (op in listOf("movsd", "vmovsd")) {
            val body = flow("mov rbx, qword ptr [r15 + 40]", "$op qword ptr [rbx + 8], xmm0", "call 0x100", "ret")
            val pointer = assertNotNull(body.pointer(1, NativeValueFlow.Location.Register("rbx")))
            assertTrue(NativeAllocationLifetime(body).noPayloadRead(setOf(0), 2, pointer))
            val read = flow("mov rbx, qword ptr [r15 + 40]", "$op xmm0, qword ptr [rbx + 8]", "call 0x100", "ret")
            assertFalse(NativeAllocationLifetime(read).noPayloadRead(setOf(0), 2, pointer))
        }
    }

    @Test
    fun payloadReadOnOneAllocationPathCannotHideAtMerge() {
        val body = flow("test edi, edi", "je 5", "mov rbx, qword ptr [r15 + 40]",
            "movsd xmm0, qword ptr [rbx + 8]", "jmp 6", "mov rbx, qword ptr [r15 + 40]", "call 0x100", "ret")
        val pointer = assertNotNull(body.pointer(6, NativeValueFlow.Location.Register("rbx")))
        assertFalse(NativeAllocationLifetime(body).noPayloadRead(setOf(2, 5), 6, pointer))
    }

    @Test
    fun registeredNonreturningUnwindIsAnExit() {
        val body = flow("mov rsi, rsp", "call 0x100", "mov rax, qword ptr [rsp + 8]", "ret")
        assertEquals(null, NativeAllocationLifetime.callerStackReads(body))
        assertEquals(emptySet(), NativeAllocationLifetime.callerStackReads(body, exceptionExit = { it == 0x100L }))
    }

    @Test
    fun checkedStackFrameKeepsCallerArgumentsSeparate() {
        val body = flow("lea rbx, [rsp - 40]", "cmp rbx, qword ptr [r15 + 8]", "jbe 0x100",
            "mov rsp, rbx", "mov rbx, qword ptr [rsp + 48]", "add rsp, 40", "ret")
        assertEquals(setOf(NativeValueFlow.Location.Stack(0, 8)),
            NativeAllocationLifetime.callerStackReads(body) { emptySet() })
        assertEquals(null, NativeAllocationLifetime.callerStackReads(body))
    }

    @Test
    fun tailTransferContributesCallerStackReads() {
        val body = flow("sub rsp, 16", "jmp 0x100")
        assertEquals(setOf(NativeValueFlow.Location.Stack(8, 8)),
            NativeAllocationLifetime.callerStackReads(body) { setOf(NativeValueFlow.Location.Stack(24, 8)) })
    }

    @Test
    fun truncatedCalleeCannotProveNoStackArguments() {
        assertEquals(null, NativeAllocationLifetime.callerStackReads(flow("mov eax, 0")))
        assertEquals(null, NativeAllocationLifetime.callerStackReads(flow("mov rdi, rsp", "call 0x100", "ret")))
    }

    @Test
    fun nativeCalleeStackArgumentsFollowItsFrame() {
        val body = flow("sub rsp, 32", "mov rax, qword ptr [rsp + 40]", "add rsp, 32", "ret")
        assertEquals(setOf(NativeValueFlow.Location.Stack(0, 8)), NativeAllocationLifetime.callerStackReads(body))
        assertEquals(emptySet(), NativeAllocationLifetime.callerStackReads(
            flow("sub rsp, 32", "mov rax, qword ptr [rsp + 16]", "add rsp, 32", "ret")))
    }

    @Test
    fun laterCallCannotReadOldObjectAsStackArgument() {
        val caller = flow("mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "call 0x200", "ret")
        val origins = setOf(NativeValueFlow.Origin.ThreadLocalLoad(0, 40))
        assertFalse(NativeAllocationLifetime(caller) { setOf(NativeValueFlow.Location.Stack(8, 8)) }.noReadAfter(2, origins))
        assertTrue(NativeAllocationLifetime(caller) { emptySet() }.noReadAfter(2, origins))
        assertFalse(NativeAllocationLifetime(caller).noReadAfter(2, origins))
    }

    @Test
    fun takingTheSpillAddressPreventsConsumption() {
        assertFalse(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "lea rax, [rsp + 8]", "ret"))
    }

    @Test
    fun nextLoopAllocationDoesNotReviveOverwrittenSpill() {
        assertTrue(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "mov qword ptr [rsp + 8], 0", "jmp 0"))
    }

    @Test
    fun savedObjectReadAfterCallPreventsConsumption() {
        assertFalse(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "mov rax, qword ptr [rsp + 8]", "ret"))
    }

    @Test
    fun partialSpillOverwriteStillRetainsAnAlias() {
        assertFalse(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "mov dword ptr [rsp + 8], 0", "mov rax, qword ptr [rsp + 8]", "ret"))
    }

    @Test
    fun unknownMergeCannotHideSavedObject() {
        assertFalse(unusedAfterCall(5, "mov rbx, qword ptr [r15 + 40]", "test edi, edi", "je 4",
            "mov rbx, 0", "mov qword ptr [rsp + 8], rbx", "call 0x100",
            "mov rax, qword ptr [rsp + 8]", "ret"))
    }

    @Test
    fun stackAdjustmentTranslatesLiveSpills() {
        assertFalse(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "sub rsp, 16", "mov rax, qword ptr [rsp + 24]", "ret"))
        assertTrue(unusedAfterCall(2, "mov rbx, qword ptr [r15 + 40]", "mov qword ptr [rsp + 8], rbx",
            "call 0x100", "add rsp, 32", "ret"))
    }

    @Test
    fun provesDisjointCardAddressFromArithmetic() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov rdi, rbx", "and rdi, -524288",
            "lea rax, [rdi + 2096]", "mov rdx, rbx", "sub rdx, rax", "shr rdx, 9",
            "mov byte ptr [rdi + rdx + 48], 0", "ret")
        val pointer = assertNotNull(flow.pointer(7, NativeValueFlow.Location.Register("rbx")))
        val memory = NativeValueFlow.memory("byte ptr [rdi + rdx + 48]")!!
        assertTrue(NativeMemoryDisjoint(flow).excludes(7, memory, pointer, 16))
        assertFalse(NativeMemoryDisjoint(flow).excludes(7, memory.copy(offset = 2096), pointer, 16))
        assertFalse(NativeMemoryDisjoint(flow).excludes(7, memory.copy(scale = 2), pointer, 16))
    }

    @Test
    fun cardArithmeticCannotDiscardAddressHighBits() {
        val code = listOf("mov rbx, qword ptr [r15 + 40]", "mov rdi, rbx", "and rdi, -524288",
            "lea rax, [rdi + 2096]", "mov rdx, rbx", "sub rdx, rax", "shr rdx, 9",
            "mov byte ptr [rdi + rdx + 48], 0", "ret")
        for ((index, narrowed) in listOf(2 to "and edi, -524288", 3 to "lea eax, [rdi + 2096]",
                5 to "sub edx, eax", 6 to "shr edx, 9")) {
            val flow = flow(*code.toMutableList().also { it[index] = narrowed }.toTypedArray())
            val pointer = assertNotNull(flow.pointer(7, NativeValueFlow.Location.Register("rbx")))
            assertFalse(NativeMemoryDisjoint(flow).excludes(7,
                NativeValueFlow.memory("byte ptr [rdi + rdx + 48]")!!, pointer, 16), narrowed)
        }
    }

    @Test
    fun disjointnessRequiresSameObjectForChunkAndIndex() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "mov rdi, rbx", "and rdi, -524288",
            "lea rax, [rdi + 2096]", "mov rdx, qword ptr [r15 + 40]", "sub rdx, rax", "shr rdx, 9",
            "mov byte ptr [rdi + rdx + 48], 0", "ret")
        val pointer = assertNotNull(flow.pointer(7, NativeValueFlow.Location.Register("rbx")))
        assertFalse(NativeMemoryDisjoint(flow).excludes(7,
            NativeValueFlow.memory("byte ptr [rdi + rdx + 48]")!!, pointer, 16))
    }

    @Test
    fun directAddressMustExcludeEntireWriteWidth() {
        val flow = flow("mov rbx, qword ptr [r15 + 40]", "nop")
        val pointer = assertNotNull(flow.pointer(1, NativeValueFlow.Location.Register("rbx")))
        val proof = NativeMemoryDisjoint(flow)
        assertTrue(proof.excludes(1, NativeValueFlow.memory("byte ptr [rbx - 8]")!!, pointer, 16))
        assertFalse(proof.excludes(1, NativeValueFlow.memory("qword ptr [rbx - 4]")!!, pointer, 16))
        assertFalse(proof.excludes(1, NativeValueFlow.memory("byte ptr [rbx + 8]")!!, pointer, 16))
    }

    @Test
    fun normalizesCacheIndexAndFreshIntegerPayload() {
        val flow = flow("mov eax, dword ptr [rsp + 32]", "mov r12d, eax", "inc r12d",
            "lea edi, [rax + 129]", "nop")
        val scalar = NativeScalarFlow(flow)
        val fresh = assertNotNull(scalar.value(4, "r12d"))
        val index = assertNotNull(scalar.value(4, "edi"))
        assertEquals(fresh, index.copy(offset = index.offset - 128))
    }

    @Test
    fun loopPhiAndSlowPathCopiesHaveOrderIndependentProvenance() {
        val flow = flow("xor eax, eax", "mov r12d, eax", "inc r12d", "lea edi, [rax + 129]",
            "je 8", "mov esi, r12d", "jmp 11", "ud2", "mov dword ptr [rsp + 40], r12d",
            "call 100", "mov esi, dword ptr [rsp + 40]", "mov eax, esi", "jne 1", "ret")
        val scalar = NativeScalarFlow(flow)
        val fresh = assertNotNull(scalar.value(4, "r12d"))
        val index = assertNotNull(scalar.value(4, "edi"))
        assertEquals(fresh, index.copy(offset = index.offset - 128))
        assertEquals(fresh, scalar.value(11, "esi"))
        val reversed = NativeScalarFlow(flow)
        assertEquals(fresh, reversed.value(11, "esi"))
        assertEquals(index, reversed.value(4, "edi"))
    }

    @Test
    fun fullWidthComparisonDoesNotForgetHighBitsOrTruncation() {
        val flow = flow("movabs rax, 0x100000001", "movq xmm1, rax", "mov eax, eax", "movq xmm2, rax", "nop")
        val scalar = NativeScalarFlow(flow)
        assertFalse(scalar.sameBits(4, "xmm1", 4, "xmm2"))
    }

    @Test
    fun savedScalarSurvivesCallButChangedScalarDoesNotMatch() {
        val flow = flow("mov eax, dword ptr [rsp + 32]", "mov dword ptr [rsp + 40], eax", "call 100",
            "mov r12d, dword ptr [rsp + 40]", "inc r12d", "nop")
        val scalar = NativeScalarFlow(flow)
        assertEquals(scalar.value(1, "eax"), scalar.value(4, "r12d"))
        assertNotEquals(scalar.value(1, "eax"), scalar.value(5, "r12d"))
    }
}
