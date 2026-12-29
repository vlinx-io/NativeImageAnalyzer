package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReferenceFieldTypes
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.assertFalse

class ReferenceFieldTypesTest {
    private fun referenceJoin(types: List<String>): String? {
        val values = types.toSet()
        return when {
            values.size == 1 -> values.single()
            "java.lang.Object" in values -> "java.lang.Object"
            "Contract" in values && values.all { it in setOf("Contract", "Left", "Right") } -> "Contract"
            values.all { it in setOf("Left", "Right") } -> "java.lang.Object"
            else -> null
        }
    }

    @Test fun aPositiveBranchCannotNarrowTheDeclarationOfBothBranches() {
        assertEquals("Contract", ReferenceFieldTypes.withPossibleValues("Contract", setOf("Left"), ::referenceJoin))
        assertEquals("java.lang.Object", ReferenceFieldTypes.withPossibleValues("java.lang.Object", setOf("Left"), ::referenceJoin))
    }

    @Test fun aDifferentBranchValueWidensAnObservedConcreteBound() {
        assertEquals("java.lang.Object", ReferenceFieldTypes.withPossibleValues("Left", setOf("Right"), ::referenceJoin))
        assertEquals("Contract", ReferenceFieldTypes.withPossibleValues("Contract", setOf("Left", "Right"), ::referenceJoin))
    }

    @Test fun possibleReferencesDoNotOverridePrimitiveOrConflictingEvidence() {
        assertNull(ReferenceFieldTypes.withPossibleValues("int", setOf("Left"), ::referenceJoin))
        assertNull(ReferenceFieldTypes.withPossibleValues("Other", setOf("Left"), ::referenceJoin))
    }

    @Test fun noWitnessLeavesTheExistingIndependentBoundUnchanged() {
        assertEquals("int", ReferenceFieldTypes.withPossibleValues("int", emptySet()) { error("no join needed") })
        assertEquals("Contract", ReferenceFieldTypes.withPossibleValues("Contract", emptySet()) { error("no join needed") })
    }

    @Test fun decodedLoadsProveReferenceStorageBeforeNonNullStoresAreResolved() {
        assertTrue(ReferenceFieldTypes.referenceStorage(setOf(4), listOf("const"), setOf("ref")))
        assertTrue(ReferenceFieldTypes.referenceStorage(setOf(4), listOf("ref?"), emptySet()))
        assertTrue(ReferenceFieldTypes.referenceStorage(setOf(4), listOf("Node"), setOf("plain")))
        assertFalse(ReferenceFieldTypes.referenceStorage(setOf(4), listOf("const", "?"), setOf("plain")))
    }

    @Test fun conflictingAccessWidthsOrPrimitiveStoresCannotProveReferenceStorage() {
        for (widths in listOf(emptySet(), setOf(8), setOf(4, 8)))
            assertFalse(ReferenceFieldTypes.referenceStorage(widths, listOf("Node"), setOf("ref")))
        for (primitive in listOf("int", "float", "long"))
            assertFalse(ReferenceFieldTypes.referenceStorage(setOf(4), listOf("Node", primitive), setOf("ref")))
    }

    @Test fun unwrittenReferenceCanUseAnIndependentCallConstraint() {
        assertEquals("Node", ReferenceFieldTypes.fromUses(4, emptyList(), setOf("ref"), setOf("Node")))
        assertNull(ReferenceFieldTypes.fromUses(4, emptyList(), setOf("plain"), setOf("Node")))
        assertNull(ReferenceFieldTypes.fromUses(8, emptyList(), setOf("ref"), setOf("Node")))
    }

    @Test fun missingConflictingAndPrimitiveUsesDoNotInventAReferenceType() {
        for (uses in listOf(emptySet(), setOf("Left", "Right"), setOf("int"), setOf("?"))) {
            assertNull(ReferenceFieldTypes.fromUses(4, emptyList(), setOf("ref"), uses))
        }
    }

    @Test fun storesRetainTheirIndependentEvidenceRequirements() {
        assertEquals("Node", ReferenceFieldTypes.fromUses(4, listOf("const"), emptySet(), setOf("Node")))
        assertEquals("Node", ReferenceFieldTypes.fromUses(4, listOf("ref?"), setOf("ref"), setOf("Node")))
        for (stores in listOf(listOf("int"), listOf("?"), listOf("Node"))) {
            assertNull(ReferenceFieldTypes.fromUses(4, stores, setOf("ref"), setOf("Node")))
        }
    }
}
