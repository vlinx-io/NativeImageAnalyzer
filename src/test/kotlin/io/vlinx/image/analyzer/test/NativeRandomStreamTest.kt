package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir1.analysis.NativeRandomStream
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame
import org.junit.jupiter.api.Test
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class NativeRandomStreamTest {
    private val constants = NativeRandomStream.bootstrapConstants()!!
    private val constructorLine = PlatformMethodLines.methods("java.util.Random")
        .single { it.name == "<init>" && it.descriptor == "()V" }.lines.min()
    private val stack = listOf(
        ResolvedInlineFrame("java.util.Random", "seedUniquifier", 1),
        ResolvedInlineFrame("java.util.Random", "<init>", constructorLine),
        ResolvedInlineFrame("com.oracle.svm.core.code.FactoryMethodHolder", "Random_constructor_test", 0),
        ResolvedInlineFrame("Example", "fill", 1))

    private val code = listOf(
        "mov r10, ${constants.seedFactor}",
        "mov rax, qword ptr [r14 + 128]", "mov rcx, rax", "imul rcx, r10",
        "lock cmpxchg qword ptr [r14 + 128], rcx", "je 10",
        "sub dword ptr [r15 + 16], 1", "jg 1", "call 1000", "jmp 1",
        "xor rcx, rdx", "mov rax, ${constants.multiplier}", "xor rcx, rax",
        "mov rdi, ${constants.mask}", "and rcx, rdi", "mov rsi, rcx", "mov ecx, 0",
        "mov edx, 3", "jmp 28",
        "mov r8, rbp", "shr r8, ${java.lang.Long.bitCount(constants.mask) - 32}",
        "mov dword ptr [rbx + rcx*4 + 8], r8d", "inc ecx", "cmp edx, ecx", "jle 34",
        "mov rsi, rbp", "jmp 28", "nop",
        "imul rsi, rax", "lea rsi, [rsi + ${constants.addend}]", "mov rbp, rsi", "and rbp, rdi",
        "jmp 19", "nop", "ret")

    private fun analyzer(rows: List<String> = code, metadata: Boolean = true, safepoint: Boolean = true,
                         array: String = "[I", clockMetadata: Boolean = true): NativeRandomStream {
        val instructions = rows.mapIndexed { at, row ->
            val prefix = if (row.startsWith("lock ")) "lock cmpxchg" else row.substringBefore(' ')
            NativeValueFlow.Instruction(at.toLong(), 1, prefix, row.removePrefix(prefix).trim())
        }
        val flow = NativeValueFlow.create(instructions)!!
        return NativeRandomStream(flow, constants, { ip ->
            if (!metadata) emptyList()
            else if (flow.instructions[ip - 1]?.args?.firstOrNull() == "2000") {
                if (clockMetadata) listOf(ResolvedInlineFrame("java.lang.System", "nanoTime", 1)) + stack.drop(1)
                else emptyList()
            } else stack
        },
            { if (safepoint && it == 1000L) "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck" else "Example.unknown" },
            { _, _ -> array })
    }

    private fun proof(rows: List<String> = code, metadata: Boolean = true, safepoint: Boolean = true,
                      array: String = "[I") = analyzer(rows, metadata, safepoint, array).prove()

    @Test fun loopCarriedStateSurvivesOnlyTheRecognizedPreservingPoll() {
        assertNotNull(proof())
        assertNull(proof(safepoint = false))
        assertNull(proof(metadata = false))
        assertNull(proof(array = "[J"))
    }

    @Test fun changedStateTransitionAndOutputShiftAreUnknown() {
        assertNull(proof(code.toMutableList().apply { this[29] = "lea rsi, [rsi + 12]" }))
        assertNull(proof(code.toMutableList().apply { this[20] = "shr r8, 17" }))
        assertNull(proof(code.toMutableList().apply { this[0] = "mov r10, 1234" }))
    }

    @Test fun skippingOutputAndEscapingStateAreRejected() {
        assertNull(proof(code.toMutableList().apply { this[32] = "je 34" }))
        assertNull(proof(code.toMutableList().apply { this[26] = "mov qword ptr [r14 + 256], rbp" }))
        assertNull(proof(code.toMutableList().apply { this[26] = "call 2000" }))
    }

    @Test fun seededAndSubclassConstructorsAreNotDefaultRandom() {
        val seeded = PlatformMethodLines.methods("java.util.Random")
            .single { it.name == "<init>" && it.descriptor == "(J)V" }.lines.min()
        kotlin.test.assertFalse(NativeRandomStream.defaultConstructor(stack.map {
            if (it.methodName == "<init>") it.copy(sourceLineNumber = seeded) else it
        }))
        kotlin.test.assertFalse(NativeRandomStream.defaultConstructor(stack.toMutableList().apply {
            add(2, ResolvedInlineFrame("ExampleSubclass", "<init>", 3))
        }))
    }

    @Test fun repeatedStoresOfTheSameStateAreNotRepeatedNextIntCalls() {
        assertNull(proof(code.toMutableList().apply { this[26] = "jmp 19" }))
        assertNull(proof(code.toMutableList().apply { this[26] = "je 19" }))
    }

    @Test fun implicitReturnUsesAndUnknownTailExitsAreNotDiscarded() {
        assertNull(proof(code.toMutableList().apply {
            this[34] = "mov rax, rbp"
            add("ret")
        }))
        assertNull(proof(code.toMutableList().apply { this[24] = "jle 3000" }))
    }

    @Test fun conditionFlagsAreStateUsesEvenWithoutARegisterRead() {
        assertNull(proof(code.toMutableList().apply {
            this[32] = "je 19"
            this[33] = "jmp 19"
        }))
        assertNull(proof(code.toMutableList().apply { this[22] = "cmovz edx, ecx" }))
        assertNull(proof(code.toMutableList().apply {
            this[23] = "nop" // INC preserves carry from the removed SHR.
            this[24] = "jb 34"
        }))
    }

    @Test fun recurrenceEvidenceDoesNotImplyADefaultConstructorBoundary() {
        val recurrence = analyzer()
        kotlin.test.assertFalse(recurrence.hasDefaultConstructorBoundary(assertNotNull(recurrence.prove())))
        val withClock = code.map { row ->
            if (row.startsWith("j")) {
                val target = row.substringAfter(' ').toInt()
                row.substringBefore(' ') + " " + if (target >= 10) target + 4 else target
            } else row
        }.toMutableList().apply {
            // Edges targeting the constructor exit must enter the clock call,
            // not jump over it to the old XOR instruction.
            this[5] = "je 10"
            addAll(10, listOf("mov qword ptr [rsp + 8], rcx", "call 2000",
                "mov rdx, rax", "mov rcx, qword ptr [rsp + 8]"))
        }
        val matched = analyzer(withClock)
        kotlin.test.assertTrue(matched.hasDefaultConstructorBoundary(assertNotNull(matched.prove())))
        val unknown = analyzer(withClock, clockMetadata = false)
        kotlin.test.assertFalse(unknown.hasDefaultConstructorBoundary(assertNotNull(unknown.prove())))
        val bypassClockOnReturn = withClock.map { row ->
            if (row.startsWith("j")) {
                val target = row.substringAfter(' ').toInt()
                row.substringBefore(' ') + " " + if (target >= 11) target + 1 else target
            } else row
        }.toMutableList().apply { add(11, "je ${withClock.size}") }
        val bypass = analyzer(bypassClockOnReturn)
        kotlin.test.assertFalse(bypass.hasDefaultConstructorBoundary(assertNotNull(bypass.prove())))
    }
}
