package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class GuardJoinsTest {
    private val a = Expr.Entry(Loc.Reg("rax"), 8)
    private val b = Expr.Entry(Loc.Reg("rbx"), 8)

    @Test fun checkedReferenceAndNullCanRefineAWiderRepresentationGroup() {
        val inputs = mapOf(10L to a, 20L to Expr.Const(0, 8))
        assertEquals(setOf("First"), GuardJoins.referenceInputBounds(inputs, "java.lang.Object",
            { it == Expr.Const(0, 8) }) { predecessor, value ->
            "First".takeIf { predecessor == 10L && value == a }
        })
    }

    @Test fun uncheckedReferenceAndNonzeroImageWordsRetainTheirFallbackBound() {
        for (other in listOf(b, Expr.Const(1234, 8))) {
            assertEquals(setOf("First", "java.lang.Object"),
                GuardJoins.referenceInputBounds(mapOf(10L to a, 20L to other), "java.lang.Object",
                    { it == Expr.Const(0, 8) }) { predecessor, value ->
                    "First".takeIf { predecessor == 10L && value == a }
                })
        }
    }

    @Test fun independentCheckedAlternativesRemainDistinctUntilTheirCommonTypeIsComputed() {
        assertEquals(setOf("First", "Second"),
            GuardJoins.referenceInputBounds(mapOf(10L to a, 20L to b), "java.lang.Object", { false }) {
                predecessor, _ -> if (predecessor == 10L) "First" else "Second"
            })
        assertEquals(setOf("java.lang.Object"),
            GuardJoins.referenceInputBounds(mapOf(10L to a), "java.lang.Object", { false }) { _, _ -> null })
    }

    @Test fun branchProofAppliesToItsPhiInputEvenWhenAnotherInputIsNull() {
        val copy = Expr.Use(SsaValue(50, Loc.Reg("rcx"), 8, 10, 10).apply { def = a })
        val edges = mapOf((10L to 30L) to GuardJoins.Fact(a, "First", true))
        assertEquals("First", GuardJoins.inputBound(copy, 10, 30, edges, ReferenceGuards::key))
        assertNull(GuardJoins.inputBound(Expr.Entry(Loc.Reg("r14"), 8), 20, 30, edges, ReferenceGuards::key))
        assertTrue(GuardJoins.merge(listOf(10L, 20L), emptyList(),
            mapOf(10L to edges.getValue(10L to 30L)), ReferenceGuards::key).isEmpty())
    }

    @Test fun edgeProofCannotMoveToOtherObjectPredecessorOrSuccessor() {
        val edges = mapOf((10L to 30L) to GuardJoins.Fact(a, "First", true),
            (10L to 40L) to GuardJoins.Fact(a, "First", false))
        assertNull(GuardJoins.inputBound(b, 10, 30, edges, ReferenceGuards::key))
        assertNull(GuardJoins.inputBound(a, 20, 30, edges, ReferenceGuards::key))
        assertNull(GuardJoins.inputBound(a, 10, 40, edges, ReferenceGuards::key))
        assertNull(GuardJoins.inputBound(a, 10, 50, edges, ReferenceGuards::key))
    }
    private fun phi() = SsaValue(1, Loc.Reg("rax"), 8, 30, 30).also {
        it.phiInputs = linkedMapOf(10L to a, 20L to b)
    }
    private fun merge(edges: Map<Long, GuardJoins.Fact>, p: SsaValue = phi()) =
        GuardJoins.merge(listOf(10L, 20L), listOf(p), edges) { it }

    @Test fun sameExceptionTypeOnBothEdgesNarrowsMergedException() {
        val p = phi()
        val facts = mapOf(10L to GuardJoins.Fact(a, "Failure", true), 20L to GuardJoins.Fact(b, "Failure", true))
        assertEquals(mapOf<Expr, Pair<String, Boolean>>(Expr.Use(p) to ("Failure" to true)), merge(facts, p))
    }

    @Test fun unguardedAndConflictingPredecessorsDoNotNarrow() {
        val first = 10L to GuardJoins.Fact(a, "Failure", true)
        assertTrue(merge(mapOf(first)).isEmpty())
        assertTrue(merge(mapOf(first, 20L to GuardJoins.Fact(b, "Other", true))).isEmpty())
        assertTrue(merge(mapOf(first, 20L to GuardJoins.Fact(b, "Failure", false))).isEmpty())
        assertTrue(merge(mapOf(first, 20L to GuardJoins.Fact(a, "Failure", true))).keys.none { it is Expr.Use })
    }

    @Test fun commonValueAndPhiCopiesKeepNegativeEvidence() {
        val copy = SsaValue(2, Loc.Reg("rcx"), 8, 10, 10).also { it.def = a }
        val facts = mapOf(10L to GuardJoins.Fact(Expr.Use(copy), "Failure", false), 20L to GuardJoins.Fact(a, "Failure", false))
        assertEquals(mapOf<Expr, Pair<String, Boolean>>(a to ("Failure" to false)), GuardJoins.merge(listOf(10L, 20L), emptyList(), facts) {
            if (it is Expr.Use) it.value.def ?: it else it
        })
        assertTrue(GuardJoins.merge(emptyList(), emptyList(), facts) { it }.isEmpty())
    }

    @Test fun differentPositiveTypesBoundTheCommonObjectAndPhi() {
        val facts = mapOf(10L to GuardJoins.Fact(a, "First", true), 20L to GuardJoins.Fact(b, "Second", true))
        val p = phi()
        assertEquals(mapOf<Expr, Set<String>>(Expr.Use(p) to setOf("First", "Second")),
            GuardJoins.alternatives(listOf(10L, 20L), listOf(p), facts) { it })
        val same = facts + (20L to GuardJoins.Fact(a, "Second", true))
        assertEquals(mapOf<Expr, Set<String>>(a to setOf("First", "Second")),
            GuardJoins.alternatives(listOf(10L, 20L), emptyList(), same) { it })
    }

    @Test fun missingNegativeOrUnrelatedEvidenceDoesNotBoundTypes() {
        val facts = mapOf(10L to GuardJoins.Fact(a, "First", true), 20L to GuardJoins.Fact(b, "Second", true))
        assertTrue(GuardJoins.alternatives(listOf(10L, 20L, 40L), listOf(phi()), facts) { it }.isEmpty())
        assertTrue(GuardJoins.alternatives(listOf(10L, 20L), listOf(phi()),
            facts + (20L to GuardJoins.Fact(b, "First", false))) { it }.isEmpty())
        assertTrue(GuardJoins.alternatives(listOf(10L, 20L), emptyList(), facts) { it }.isEmpty())
        assertTrue(GuardJoins.alternatives(emptyList(), emptyList(), facts) { it }.isEmpty())
    }

    @Test fun inheritedBoundsJoinOnlyForTheSameObjectOnEveryPath() {
        val facts: Map<Long, Map<Expr, Set<String>>> = mapOf(10L to mapOf(a to setOf("Left"), b to setOf("Other")),
            20L to mapOf(a to setOf("Right")))
        assertEquals(mapOf<Expr, Set<String>>(a to setOf("Left", "Right")),
            GuardJoins.positiveBounds(listOf(10L, 20L), emptyList(), facts) { it })
    }

    @Test fun missingPredecessorOrMissingValuePreventsInheritedBounds() {
        val facts: Map<Long, Map<Expr, Set<String>>> = mapOf(10L to mapOf(a to setOf("Left")), 20L to emptyMap())
        assertTrue(GuardJoins.positiveBounds(listOf(10L, 20L), emptyList(), facts) { it }.isEmpty())
        assertTrue(GuardJoins.positiveBounds(listOf(10L, 30L), emptyList(), facts) { it }.isEmpty())
    }

    @Test fun phiUsesEachPredecessorsOwnBound() {
        val p = phi()
        val facts: Map<Long, Map<Expr, Set<String>>> = mapOf(10L to mapOf(a to setOf("Left")), 20L to mapOf(b to setOf("Right")))
        assertEquals(mapOf<Expr, Set<String>>(Expr.Use(p) to setOf("Left", "Right")),
            GuardJoins.positiveBounds(listOf(10L, 20L), listOf(p), facts) { it })
    }
}
