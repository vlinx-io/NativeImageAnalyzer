package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir0.analysis.IR0VariableReads
import io.vlinx.image.analyzer.ir0.analysis.data.Expression
import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class IR0VariableReadsTest {
    @Test fun typedAccumulatorReadsThePreviousIterationAndItsInput() {
        val value = NativeScalarOperation("integer:add", 4, listOf("rbx", "r9"))
        val facts = IR0VariableReads.analyze(AssignInsn(1, "rbx", value, false, null))
        assertEquals("rbx", facts.assign)
        assertEquals(setOf("rbx", "r9"), facts.values)
    }

    @Test fun nestedWordOperationsKeepReadsAndDoNotReadQuotedRegisterNames() {
        val product = NativeScalarOperation("integer:imul", 8, listOf(
            NativeScalarOperation("integer:signedWiden", 8, listOf("rax")), 123456789L))
        val choice = NativeScalarOperation("integerSelect:b", 4, listOf("r8", "r9", product, "var@[rsi+8]"))
        val value = Expression(listOf(choice, "+", "\"rdx\""))
        val facts = IR0VariableReads.analyze(AssignInsn(1, "rcx", value, false, null))
        assertEquals("rcx", facts.assign)
        assertEquals(setOf("r8", "r9", "rax", "rsi", "var@[rsi+8]"), facts.values)
    }
    @Test fun sharedTypedExpressionIsVisitedOnceWithoutLosingReads() {
        var rendered = 0
        val leaf = object { override fun toString(): String { rendered++; return "r9" } }
        var value: Any = NativeScalarOperation("integer:add", 4, listOf("rax", leaf))
        repeat(10) { value = Expression(listOf(value, "+", value)) }
        val insn = AssignInsn(1, "rcx", value, false, null)
        rendered = 0
        insn.brief()
        val renderingCost = rendered
        rendered = 0
        val facts = IR0VariableReads.analyze(insn)
        assertEquals(setOf("rax", "r9"), facts.values)
        assertEquals("rcx", facts.assign)
        assertEquals(renderingCost + 1, rendered)
    }

}
