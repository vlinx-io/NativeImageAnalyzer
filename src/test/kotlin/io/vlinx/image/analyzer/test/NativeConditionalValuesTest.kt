package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeConditionalValuesTest {
    @Test fun structurallyEqualSharedDagsDoNotNeedRecursiveHashing() {
        fun expression(leaf: Int): NativeConditionalValues.Value {
            var node: NativeConditionalValues.Value = NativeConditionalValues.Value.Constant(leaf)
            repeat(40) { node = NativeConditionalValues.Value.Operation("add", listOf(node, node)) }
            return node
        }
        val a = expression(1); val b = expression(1); val c = expression(2)
        assertTrue(NativeConditionalValues.sameValue(a, b))
        assertFalse(NativeConditionalValues.sameValue(a, c))
        assertSame(a, NativeConditionalValues.unanimous(listOf(a, b)))
        assertNull(NativeConditionalValues.unanimous(listOf(a, c)))
        assertNull(NativeConditionalValues.unanimous(emptyList()))
    }

    @Test fun structuralComparisonRetainsWidthsSitesPredicatesAndDefinitionKeys() {
        val a = NativeConditionalValues.Value.Constant(1)
        val b = NativeConditionalValues.Value.Call(20)
        val join = NativeConditionalValues.Value.Join(linkedMapOf(10L to a, 20L to b))
        assertTrue(NativeConditionalValues.sameValue(join, NativeConditionalValues.Value.Join(linkedMapOf(20L to b, 10L to a))))
        assertFalse(NativeConditionalValues.sameValue(join, join.copy(bytes = 8)))
        assertFalse(NativeConditionalValues.sameValue(join, join.copy(definitions = mapOf(11L to a, 20L to b))))
        val div = NativeConditionalValues.Value.Division(30, false, join, a)
        assertFalse(NativeConditionalValues.sameValue(div, div.copy(address = 31)))
        assertFalse(NativeConditionalValues.sameValue(div, div.copy(remainder = true)))
        val select = NativeConditionalValues.Value.Select(40, true, a, b, div, join)
        assertFalse(NativeConditionalValues.sameValue(select, select.copy(equal = false)))
        assertFalse(NativeConditionalValues.sameValue(select, select.copy(comparison = "b")))
        assertFalse(NativeConditionalValues.sameValue(a, NativeConditionalValues.Value.WideConstant(1)))
    }

    @Test fun sharedConditionalDagIsVisitedOncePerObject() {
        val leaf = NativeConditionalValues.Value.Constant(1)
        var root: NativeConditionalValues.Value = leaf
        repeat(40) { root = NativeConditionalValues.Value.Operation("add", listOf(root, root)) }
        var visits = 0
        assertFalse(NativeConditionalValues.anyValue(root) { visits++; false })
        assertEquals(41, visits)
        assertFalse(NativeConditionalValues.hasCall(root))
        assertFalse(NativeConditionalValues.hasJoin(root))
        assertFalse(NativeConditionalValues.hasSelect(root))
    }

    @Test fun sharedDagChecksKeepAllKindsOfChildren() {
        val constant = NativeConditionalValues.Value.Constant(1)
        val call = NativeConditionalValues.Value.Call(30)
        val join = NativeConditionalValues.Value.Join(mapOf(10L to constant, 20L to call))
        val select = NativeConditionalValues.Value.Select(40, true, constant, constant, constant, join)
        val division = NativeConditionalValues.Value.Division(50, false, constant, select)
        val root = NativeConditionalValues.Value.Operation("add", listOf(division, division))
        assertTrue(NativeConditionalValues.hasCall(root))
        assertTrue(NativeConditionalValues.hasJoin(root))
        assertTrue(NativeConditionalValues.hasSelect(root))
        assertTrue(NativeConditionalValues.anyValue(root) { it === call })
    }

    @Test fun oneComparisonResultCanDriveAProvedDispatch() {
        val code = mutableListOf("call 100", "test eax, eax", "mov esi, 0", "mov edi, -1",
            "cmove esi, edi", "cmp esi, 0", "je 8", "ret", "ret")
        assertTrue(resolver(code).controlsBranch())
        assertFalse(resolver(code, false).controlsBranch())
        code[1] = "test al, al"
        assertFalse(resolver(code).controlsBranch())
    }

    @Test fun selectionWithoutABranchDoesNotEnableControlFlowRestoration() {
        val code = listOf("call 100", "test eax, eax", "mov esi, 0", "mov edi, -1",
            "cmove esi, edi", "cmp esi, 0", "ret")
        assertFalse(resolver(code).controlsBranch())
    }

    private fun resolver(code: List<String>, knownCall: Boolean = true): NativeConditionalValues {
        val graph = NativeValueFlow.create(code.mapIndexed { n, text ->
            NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        return NativeConditionalValues(graph, { knownCall })
    }
    @Test fun conditionalChoiceKeepsEveryIncomingDefinition() {
        val code = listOf("test ecx, ecx", "je 5", "call 100", "jmp 6", "nop", "mov eax, 1",
            "test eax, eax", "mov esi, 7", "mov edi, -1", "cmove esi, edi", "cmp esi, 0", "ret")
        val result = assertIs<NativeConditionalValues.Value.Select>(resolver(code).value(10, "esi"))
        assertEquals(setOf(2L, 5L), assertIs<NativeConditionalValues.Value.Join>(result.left).definitions.keys)
        assertEquals(NativeConditionalValues.Value.Constant(-1), result.yes)
        assertEquals(NativeConditionalValues.Value.Constant(7), result.no)
        assertNull(resolver(code, false).value(10, "esi"))
    }
    @Test fun flagClobbersAndPartialWritesDoNotBecomeIntegerSelections() {
        val code = mutableListOf("mov eax, 1", "mov esi, 3", "mov edi, 4", "test eax, eax", "nop", "cmovne esi, edi", "ret")
        assertNotNull(resolver(code).value(6, "esi"))
        code[4] = "add ebx, 1"
        assertNull(resolver(code).value(6, "esi"))
        code[4] = "nop"
        code[0] = "mov al, 1"
        assertNull(resolver(code).value(6, "esi"))
    }
    @Test fun registerReuseCannotChangeTheValueAtAnEarlierCompare() {
        val code = listOf("mov eax, 1", "mov esi, 3", "mov edi, 4", "cmp eax, 1", "mov eax, 9", "cmove esi, edi", "ret")
        val result = assertIs<NativeConditionalValues.Value.Select>(resolver(code).value(6, "esi"))
        assertEquals(NativeConditionalValues.Value.Constant(1), result.left)
    }
    @Test fun arithmeticAfterAJoinKeepsTheCallAndTheDefault() {
        val code = listOf("test ecx, ecx", "je 5", "call 100", "jmp 6", "nop", "mov eax, 7",
            "lea edx, [rax + 17]", "or edx, 0xfffffffb", "cmp edx, 3", "ret")
        val proof = resolver(code)
        assertTrue(proof.needsScalarMerges())
        assertTrue(proof.needsScalarMergesBeyond(5))
        assertFalse(proof.needsScalarMergesBeyond(10))
        val value = assertIs<NativeConditionalValues.Value.Operation>(proof.value(8, "edx"))
        assertEquals("or", value.operation)
        assertEquals(NativeConditionalValues.Value.Constant(-5), value.arguments[1])
        assertTrue(NativeConditionalValues.hasJoin(value))
        assertTrue(NativeConditionalValues.hasCall(value))
        assertNull(resolver(code, false).value(8, "edx"))
    }
    @Test fun wideDefinitionsTruncateExplicitlyAndPartialDefinitionsRemainUnknown() {
        val truncated = assertIs<NativeConditionalValues.Value.Operation>(
            resolver(listOf("mov rax, 0x100000001", "ret")).value(1, "eax"))
        assertEquals("truncate", truncated.operation)
        assertEquals(NativeConditionalValues.Value.WideConstant(0x100000001), truncated.arguments.single())
        assertNull(resolver(listOf("mov al, 1", "add eax, 2", "ret")).value(2, "eax"))
        val loop = listOf("mov eax, 1", "add eax, 2", "test ecx, ecx", "jne 1", "ret")
        assertNull(resolver(loop).value(4, "eax"))
    }
    @Test fun aCompleteDefaultDefinitionStillNeedsItsOutgoingJump() {
        val code = listOf("test ecx, ecx", "je 7", "call 100", "jmp 4", "lea edx, [rax + 17]",
            "cmp edx, 3", "ret", "mov eax, 7", "jmp 4")
        assertTrue(resolver(code).needsScalarMergesBeyond(8))
        assertFalse(resolver(code).needsScalarMergesBeyond(9))
    }
    @Test fun loopCallPhisRemainAvailableOnlyToTheLoopLowering() {
        val code = listOf("mov eax, 7", "cmp eax, 3", "je 5", "call 100", "jmp 1", "ret")
        val proof = resolver(code)
        assertIs<NativeConditionalValues.Value.Join>(proof.value(1, "eax"))
        assertNull(proof.nonCyclicValue(1, "eax"))
        assertFalse(proof.needsScalarMerges())
    }
    @Test fun unsignedConditionalMoveKeepsItsPredicate() {
        val code = listOf("mov eax, -1", "mov edx, 2", "mov ecx, 3", "cmp eax, 1", "cmovb edx, ecx", "ret")
        val select = assertIs<NativeConditionalValues.Value.Select>(resolver(code).value(5, "edx"))
        assertEquals("b", select.comparison)
        assertEquals(NativeConditionalValues.Value.Constant(-1), select.left)
    }
    @Test fun integerDestinationDoesNotNarrowAWordComparison() {
        val code = listOf("mov rax, 0x100000000", "mov edx, 2", "mov ecx, 3", "cmp rax, 1", "cmovg edx, ecx", "ret")
        assertNull(resolver(code).value(5, "edx"))
    }

    @Test fun mainArrayLengthSurvivesASpillAndCallWithoutConfusingAnObjectField() {
        val code = listOf("mov eax, dword ptr [rdi + 4]", "mov dword ptr [rsp + 8], eax",
            "call 100", "mov ecx, dword ptr [rsp + 8]", "cmp ecx, 2", "ret")
        val graph = NativeValueFlow.create(code.mapIndexed { n, text ->
            NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        assertEquals(NativeConditionalValues.Value.ArgumentLength,
            NativeConditionalValues(graph, { true }, true).value(4, "ecx"))
        assertNull(NativeConditionalValues(graph, { true }, false).value(4, "ecx"))
    }

    @Test fun exceptionalEdgeCannotUseTheNormalIntegerReturn() {
        val code = listOf("call 100", "mov ecx, eax", "jmp 5", "mov ecx, eax", "jmp 5", "cmp ecx, 0", "ret")
        val graph = NativeValueFlow.create(code.mapIndexed { n, text ->
            NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) },
            exceptionTargets = mapOf(0L to setOf(3L)))!!
        assertNull(NativeConditionalValues(graph, { true }).value(5, "ecx"))
    }

    @Test fun signedDivisionRequiresTheSameSignExtendedNumeratorAndKeepsItsEvaluationSite() {
        val code = mutableListOf("call 100", "mov ecx, eax", "mov eax, 19", "cdq", "nop", "idiv ecx", "ret")
        val quotient = assertIs<NativeConditionalValues.Value.Division>(resolver(code).value(6, "eax"))
        assertEquals(5L, quotient.address)
        assertFalse(quotient.remainder)
        assertEquals(NativeConditionalValues.Value.Constant(19), quotient.numerator)
        assertEquals(NativeConditionalValues.Value.Call(0), quotient.divisor)
        assertTrue(assertIs<NativeConditionalValues.Value.Division>(resolver(code).value(6, "edx")).remainder)
        code[4] = "mov eax, 20"
        assertNull(resolver(code).value(6, "eax"))
        code[4] = "mov edx, 0"
        assertNull(resolver(code).value(6, "eax"))
    }

}
