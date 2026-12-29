package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ArgumentFlowTest {
    @Test fun possiblePointerOriginsSurviveParameterSwapAndOtherInputs() {
        val a = Loc.Reg("rdi"); val b = Loc.Reg("rsi")
        val phi = SsaValue(20, a, 8, 3, 3).apply {
            phiInputs = linkedMapOf(1L to Expr.Entry(a, 8), 2L to Expr.Entry(b, 8), 4L to Expr.Const(0, 8))
        }
        assertTrue(ArgumentFlow.mayForward(Expr.Use(phi), a))
        assertTrue(ArgumentFlow.mayForward(Expr.Use(phi), b))
        assertFalse(ArgumentFlow.mayForward(Expr.Use(phi), Loc.Reg("rdx")))
        assertNull(ArgumentFlow.parameters(Expr.Use(phi), setOf(a, b)))
    }

    @Test fun conditionalPointerOriginDoesNotDependOnWhichArmIsChosen() {
        val a = Loc.Reg("rdi")
        val select = Expr.Select(Expr.Const(1, 4), Expr.Entry(a, 8), Expr.Const(0, 8), 8)
        assertTrue(ArgumentFlow.mayForward(select, a))
        assertFalse(ArgumentFlow.mayForward(select, Loc.Reg("rsi")))
    }

    @Test fun cyclicPointerCopiesRequireAnActualEntryOrigin() {
        val a = Loc.Reg("rdi")
        val phi = SsaValue(21, a, 8, 3, 3)
        phi.phiInputs = linkedMapOf(1L to Expr.Use(phi))
        assertFalse(ArgumentFlow.mayForward(Expr.Use(phi), a))
        phi.phiInputs!![2L] = Expr.Entry(a, 8)
        assertTrue(ArgumentFlow.mayForward(Expr.Use(phi), a))
    }

    @Test fun loadedAndTransformedValuesAreNotUnchangedPointers() {
        val a = Loc.Reg("rdi"); val entry = Expr.Entry(a, 8)
        for (e in listOf(Expr.Load(entry, 8), Expr.Trunc(entry, 4),
            Expr.Binary(BinOp.ADD, entry, Expr.Const(8, 8), 8)))
            assertFalse(ArgumentFlow.mayForward(e, a))
    }

    @Test fun referenceAssignmentConstraintsRequireOneCompatibleDeclaredType() {
        val subtype = { a: String, b: String -> a == "Child" && b == "Parent" }
        assertNull(ArgumentFlow.constrainedType(emptySet(), subtype))
        assertEquals("Parent", ArgumentFlow.constrainedType(setOf("Parent"), subtype))
        assertEquals("Child", ArgumentFlow.constrainedType(setOf("Parent", "Child"), subtype))
        assertNull(ArgumentFlow.constrainedType(setOf("Parent", "Unrelated"), subtype))
    }

    @Test fun declaredReferencesFollowCopiesWithoutInventingTypesForUnknownOrigins() {
        val links = mapOf(1 to listOf(2, 3), 2 to listOf(1, 4), 3 to listOf(5))
        val declared = mapOf(4 to "api.Input", 5 to "java.lang.Object")
        assertEquals(setOf("api.Input", "java.lang.Object"),
            ArgumentFlow.declaredReferences(1, { declared[it] }, { links[it].orEmpty() }))
        assertNull(ArgumentFlow.declaredReferences(1, { declared[it]?.takeUnless { it == "java.lang.Object" } },
            { links[it].orEmpty() }))
        assertNull(ArgumentFlow.declaredReferences(1, { null }, { listOf(it) }))
        val unanchoredSibling = mapOf(1 to listOf(2, 3), 3 to listOf(3))
        assertNull(ArgumentFlow.declaredReferences(1, { if (it == 2) "api.Input" else null },
            { unanchoredSibling[it].orEmpty() }))
    }

    @Test fun declarationBoundsStopAtTheDeclaredParameterInsteadOfWideningItFromItsCallers() {
        val links = mapOf(1 to listOf(2), 2 to listOf(3))
        val declared = mapOf(2 to "api.Input", 3 to "java.lang.Object")
        assertEquals(setOf("api.Input"),
            ArgumentFlow.declaredReferences(1, { declared[it] }, { links[it].orEmpty() }))
        // Concrete observations remain a separate graph and retain their precision.
        assertEquals(setOf("api.Concrete"),
            ArgumentFlow.observed(1, { if (it == 3) listOf("api.Concrete") else emptyList() }, { links[it].orEmpty() }))
    }

    @Test fun recursiveForwardingUsesExternalEvidence() {
        val links = mapOf(1 to listOf(1, 2), 2 to listOf(1, 3))
        val types = mapOf(3 to listOf("boolean[][]"))
        assertEquals(setOf("boolean[][]"), ArgumentFlow.observed(1, { types[it].orEmpty() }, { links[it].orEmpty() }))
        assertEquals(emptySet(), ArgumentFlow.observed(1, { emptyList<String>() }, { links[it].orEmpty() }))
    }

    @Test fun AllCallersContributeAcrossMutualRecursion() {
        val links = mapOf(1 to listOf(2, 3), 2 to listOf(1, 4))
        val types = mapOf(3 to listOf("int[]"), 4 to listOf("boolean[][]"))
        assertEquals(setOf("int[]", "boolean[][]"), ArgumentFlow.observed(1, { types[it].orEmpty() }, { links[it].orEmpty() }))
    }

    @Test fun resultProducersFollowWrapperInputsWithoutInventingAnUnanchoredProducer() {
        val callback = 100L to 1
        val wrapper = 200L to 2
        val caller = 300L to 0
        val links = mapOf(callback to listOf(wrapper), wrapper to listOf(callback, caller))
        val producers = mapOf(caller to listOf(400L, 500L))
        assertEquals(setOf(400L, 500L), ArgumentFlow.observed(callback,
            { producers[it].orEmpty() }, { links[it].orEmpty() }))
        assertEquals(emptySet(), ArgumentFlow.observed(callback,
            { emptyList<Long>() }, { links[it].orEmpty() }))
        assertEquals(emptySet(), ArgumentFlow.observed(600L to 0,
            { producers[it].orEmpty() }, { links[it].orEmpty() }))
    }

    @Test fun loopCarriedParameterCopiesKeepTheirOrigins() {
        val a = Loc.Reg("rdi"); val b = Loc.Reg("rsi")
        val phi = SsaValue(0, a, 8, 1, 1)
        val copy = SsaValue(1, a, 8, 1, 2).also { it.def = Expr.Use(phi) }
        phi.phiInputs = mutableMapOf(0L to Expr.Entry(a, 8), 1L to Expr.Use(copy), 2L to Expr.Entry(b, 8))
        assertEquals(setOf(a, b), ArgumentFlow.parameters(Expr.Use(copy), setOf(a, b)))
        phi.phiInputs!![3L] = Expr.Const(0, 8)
        assertNull(ArgumentFlow.parameters(Expr.Use(copy), setOf(a, b)))
    }

    @Test fun transformedValuesAndUnanchoredCyclesAreNotForwarded() {
        val loc = Loc.Reg("rdi")
        assertNull(ArgumentFlow.parameters(Expr.Trunc(Expr.Entry(loc, 8), 4), setOf(loc)))
        val phi = SsaValue(0, loc, 8, 1, 1)
        phi.phiInputs = mutableMapOf(1L to Expr.Use(phi))
        assertNull(ArgumentFlow.parameters(Expr.Use(phi), setOf(loc)))
    }
}
