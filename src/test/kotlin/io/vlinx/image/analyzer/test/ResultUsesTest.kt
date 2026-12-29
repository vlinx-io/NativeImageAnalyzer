package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ResultUsesTest {
    private fun function(vararg statements: Stmt, unsupported: List<String> = emptyList()): SsaFunction {
        val block = SsaBlock(1, emptyList()).apply { stmts.addAll(statements) }
        return SsaFunction(1, mapOf(1L to block), emptyList(), unsupported)
    }

    @Test fun overwrittenCallResultsRemainDiscardedBeforeHighLevelEmission() {
        val first = CallSite(1, 100, null)
        val last = CallSite(2, 200, null)
        val f = function(Stmt.Call(1, first), Stmt.Call(2, last),
            Stmt.Return(3, mapOf(Loc.Reg("rax") to Expr.CallResult(last, Loc.Reg("rax"), 8))))
        assertEquals(listOf(ResultUses.Observation(first, false, false),
            ResultUses.Observation(last, false, true)), ResultUses.conservative(f, false) { emptyList() })
        assertTrue(ResultUses.conservative(f, true) { emptyList() }.none { it.forwarded })
    }

    @Test fun unresolvedCallInputsAndIndirectTargetsCannotHideConsumers() {
        val first = CallSite(1, 100, null)
        val result = Expr.CallResult(first, Loc.Reg("rax"), 8)
        val next = CallSite(2, null, null).apply { env = mapOf(Loc.Reg("r12") to result) }
        val f = function(Stmt.Call(1, first), Stmt.Call(2, next))
        assertTrue(ResultUses.conservative(f, false) { null }.first().used)
        next.env = emptyMap(); next.indirect = result
        assertTrue(ResultUses.conservative(f, false) { emptyList() }.first().used)
    }

    @Test fun storesIntrinsicsAndDeadCopiesAreConservativeConsumers() {
        val first = CallSite(1, 100, null)
        val result = Expr.CallResult(first, Loc.Reg("rax"), 8)
        val copy = SsaValue(1, Loc.Reg("rbx"), 8, 1, 2).apply { def = result }
        val copied = SsaValue(2, Loc.Reg("rcx"), 8, 1, 3).apply { def = Expr.Use(copy) }
        for (consumer in listOf(Stmt.Store(4, result, Expr.Const(0, 4), 4),
            Stmt.Store(4, Expr.Const(16, 8), result, 8),
            Stmt.Intrinsic(4, "opaque", listOf(result)), Stmt.Assign(copied))) {
            val f = function(Stmt.Call(1, first), Stmt.Assign(copy), consumer)
            assertTrue(ResultUses.conservative(f, false) { emptyList() }.first().used)
        }
    }

    @Test fun unsupportedInstructionsPreventEarlyDiscardProof() {
        val call = CallSite(1, 100, null)
        assertTrue(ResultUses.conservative(function(Stmt.Call(1, call),
            unsupported = listOf("unknown instruction")), false) { emptyList() }.isEmpty())
    }

    @Test fun zeroWidthFlagsCarryRealBooleanResultUses() {
        val call = CallSite(1, 100, null)
        val result = Expr.CallResult(call, Loc.Reg("rax"), 8)
        val flags = SsaValue(1, Loc.Flags, 0, 0, 2).apply {
            def = Expr.Flags(FlagKind.TEST, Expr.Trunc(result, 4), Expr.Const(1, 4), 4)
        }
        assertEquals(setOf(call), ResultUses.calls(listOf(Expr.Cond(Cc.NE, Expr.Use(flags)) to 1)))
    }

    @Test fun recursionAloneCannotProveDiscardBeforeExternalCallersAreSeen() {
        assertFalse(ResultUses.unused(1, { setOf(false) }, { setOf(1L, 2L) }, { false }))
        assertTrue(ResultUses.unused(1, { setOf(false) }, { setOf(1L, 2L) }, { it == 2L }))
    }

    @Test fun scalarOverwriteDoesNotConsumePreviousCallsUpperLanes() {
        val call = CallSite(1, 100, null)
        val result = Expr.CallResult(call, Loc.Reg("xmm0"), 16)
        val write = Expr.Insert(result, Expr.Const(17, 8), 16)
        assertEquals(emptySet(), ResultUses.calls(listOf(write to 8)))
        assertEquals(setOf(call), ResultUses.calls(listOf(write to 16)))
        val scalar = Expr.Trunc(result, 8)
        val use = Expr.Insert(result, Expr.Float("mul", listOf(scalar, Expr.Const(1, 8)), 8), 16)
        assertEquals(setOf(call), ResultUses.calls(listOf(use to 8)))
    }

    @Test fun demandedBitsPropagateThroughCopiesAndCyclicPhis() {
        val call = CallSite(1, 100, null)
        val phi = SsaValue(1, Loc.Reg("xmm0"), 16, 0, 0)
        phi.phiInputs = linkedMapOf(0L to Expr.Use(phi), 1L to Expr.Insert(
            Expr.CallResult(call, Loc.Reg("xmm0"), 16), Expr.Const(3, 4), 16))
        assertEquals(emptySet(), ResultUses.calls(listOf(Expr.Use(phi) to 4)))
        assertEquals(setOf(call), ResultUses.calls(listOf(Expr.Use(phi) to 8)))
    }

    @Test fun unusedSelfAndMutualRecursiveReturnsAreNotConsumers() {
        val uses = mapOf(1L to setOf(false), 2L to setOf(false))
        assertTrue(ResultUses.unused(1, { uses[it].orEmpty() }, { setOf(it) }, { true }))
        assertTrue(ResultUses.unused(1, { uses[it].orEmpty() }, { setOf(if (it == 1L) 2L else 1L) }, { it == 2L }))
    }

    @Test fun RealConsumerKeepsEveryForwardedResultIncludingRecursiveCycles() {
        val uses = mapOf(1L to setOf(false), 2L to setOf(false), 3L to setOf(false, true))
        val links = mapOf(1L to setOf(2L), 2L to setOf(1L, 3L))
        assertFalse(ResultUses.unused(1, { uses[it].orEmpty() }, { links[it].orEmpty() }, { true }))
        assertFalse(ResultUses.unused(2, { uses[it].orEmpty() }, { links[it].orEmpty() }, { true }))
    }

    @Test fun missingCallerEvidenceDoesNotProveUnused() {
        assertFalse(ResultUses.unused(1, { emptySet() }, { emptySet() }, { true }))
        assertFalse(ResultUses.unused(1, { if (it == 1L) setOf(false) else emptySet() }, { setOf(2L) }, { true }))
    }

    @Test fun laterConsumerEvidenceInvalidatesEarlierUnusedConclusion() {
        val uses = mutableMapOf(1L to setOf(false), 2L to setOf(false))
        val links = mapOf(1L to setOf(2L), 2L to setOf(1L))
        assertTrue(ResultUses.unused(1, { uses[it].orEmpty() }, { links[it].orEmpty() }, { true }))
        uses[2L] = setOf(false, true)
        assertFalse(ResultUses.unused(1, { uses[it].orEmpty() }, { links[it].orEmpty() }, { true }))
    }
}
