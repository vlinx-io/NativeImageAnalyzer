package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReferenceGuardsTest {
    @Test fun edgeGuardCannotTypeASeparateReadOfTheSameAddress() {
        val first = Expr.Ext(load, false, 8)
        val second = Expr.Ext(Expr.Load(load.address, load.width), false, 8)
        val edges = mapOf((10L to 20L) to GuardJoins.Fact(decode(first), "First", true))
        assertEquals("First", ReferenceGuards.inputType(decode(copied(first)), 10, 20, edges,
            ReferenceGuards.loadCounts(listOf(first))))
        assertNull(ReferenceGuards.inputType(decode(second), 10, 20, edges,
            ReferenceGuards.loadCounts(listOf(first, second))))
        assertNull(ReferenceGuards.inputType(decode(first), 10, 20, edges, emptyMap()))
    }

    @Test fun edgeGuardForAnEntryValueNeedsNoMemoryIdentityAssumption() {
        val value: Expr = Expr.Entry(Loc.Reg("rsi"), 8)
        val edges = mapOf((10L to 20L) to GuardJoins.Fact(value, "First", true))
        assertEquals("First", ReferenceGuards.inputType(value, 10, 20, edges, emptyMap()))
        assertNull(ReferenceGuards.inputType(value, 10, 30, edges, emptyMap()))
    }

    @Test fun compressedPhiInputMatchesItsDecodedPredecessorGuard() {
        val load = Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4)
        val value = SsaValue(90, Loc.Reg("rcx"), 8, 1, 1).apply { def = Expr.Ext(load, false, 8) }
        val expected = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("r14"), 8),
            Expr.Binary(BinOp.MUL, Expr.Ext(load, false, 8), Expr.Const(8, 8), 8), 8)
        val actual = assertNotNull(ReferenceGuards.decodedWord(Expr.Use(value)))
        assertEquals(ReferenceGuards.key(expected), ReferenceGuards.key(actual))
        val guards = mapOf((10L to ReferenceGuards.key(expected)) to (setOf("Policy") to true))
        assertEquals("Policy", ReferenceGuards.positiveType(actual, 10L, guards, { null }, { it.singleOrNull() }))
        assertNull(ReferenceGuards.positiveType(actual, 20L, guards, { null }, { it.singleOrNull() }))
        assertNull(ReferenceGuards.decodedWord(Expr.Entry(Loc.Reg("rdi"), 8)))
    }

    private val load = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4)
    private fun decode(value: Expr) = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("r14"), 8),
        Expr.Binary(BinOp.MUL, value, Expr.Const(8, 8), 8), 8)
    private fun copied(value: Expr) = Expr.Use(SsaValue(1, Loc.Slot(16), value.width, 1, 1).apply { def = value })

    @Test fun aNewReadOfTheSameFieldMustNotReuseAnOlderObjectsGuard() {
        val first = Expr.Ext(load, false, 8)
        val second = Expr.Ext(Expr.Load(load.address, load.width), false, 8)
        assertEquals(ReferenceGuards.key(decode(first)), ReferenceGuards.key(decode(second)))
        assertTrue(ReferenceGuards.uniqueLoads(decode(copied(first)), ReferenceGuards.loadCounts(listOf(first))))
        assertFalse(ReferenceGuards.uniqueLoads(decode(second), ReferenceGuards.loadCounts(listOf(first, second))))
        assertFalse(ReferenceGuards.uniqueLoads(decode(first), emptyMap()))
        assertTrue(ReferenceGuards.uniqueLoads(Expr.Entry(Loc.Reg("rdi"), 8), emptyMap()))
    }

    @Test fun aDominatingPositiveCheckTypesAnOtherwiseUnknownLoadedArgument() {
        val value = decode(Expr.Ext(load, false, 8))
        val key = ReferenceGuards.key(value)
        val guards = mapOf((10L to key) to (setOf("Server") to true))
        assertEquals("Server", ReferenceGuards.positiveType(copied(value), 20L, guards,
            { if (it == 20L) 10L else null }, { it.singleOrNull() }))
        assertNull(ReferenceGuards.positiveType(value, 30L, guards,
            { if (it == 30L) 0L else null }, { it.singleOrNull() })) // sibling branch
        val other = decode(Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4), false, 8))
        assertNull(ReferenceGuards.positiveType(other, 20L, guards,
            { if (it == 20L) 10L else null }, { it.singleOrNull() }))
    }

    @Test fun exclusionsAndMissingPathsCannotCreateAReferenceType() {
        val value: Expr = Expr.Entry(Loc.Reg("rdi"), 8)
        for (guards in listOf(emptyMap(), mapOf((10L to value) to (setOf("Server") to false))))
            assertNull(ReferenceGuards.positiveType(value, 20L, guards,
                { if (it == 20L) 10L else null }, { "invented" }))
        assertNull(ReferenceGuards.positiveType(value, null, emptyMap(), { null }, { "invented" }))
        assertNull(ReferenceGuards.positiveType(value, 20L, emptyMap(), { if (it == 20L) 10L else 20L }, { "invented" }))
    }

    @Test fun positiveJoinAlternativesMustRemainConsistentWithExclusions() {
        val value: Expr = Expr.Entry(Loc.Reg("rdi"), 8)
        val guards = mapOf((10L to value) to (setOf("Left", "Right") to true),
            (20L to value) to (setOf("Left") to false))
        assertEquals("Right", ReferenceGuards.positiveType(value, 20L, guards,
            { if (it == 20L) 10L else null }, { it.singleOrNull() }))
        assertNull(ReferenceGuards.positiveType(value, 20L,
            guards + ((20L to value) to (setOf("Left", "Right") to false)),
            { if (it == 20L) 10L else null }, { it.singleOrNull() }))
    }

    @Test fun zeroExtendedDwordCopiesRetainTheSameHubGuard() {
        val original = Expr.Ext(load, false, 8)
        val roundtrip = Expr.Ext(Expr.Trunc(copied(original), 4), false, 8)
        assertEquals(ReferenceGuards.key(decode(original)), ReferenceGuards.key(decode(copied(roundtrip))))
    }

    @Test fun highBitsOfAnUnconstrainedQwordCannotBeDropped() {
        val wide = Expr.Entry(Loc.Reg("rsi"), 8)
        assertNotEquals(ReferenceGuards.key(decode(wide)),
            ReferenceGuards.key(decode(Expr.Ext(Expr.Trunc(wide, 4), false, 8))))
    }

    @Test fun signedAndNarrowedCopiesRemainDifferent() {
        val original = decode(Expr.Ext(load, false, 8))
        assertNotEquals(ReferenceGuards.key(original), ReferenceGuards.key(decode(Expr.Ext(load, true, 8))))
        assertNotEquals(ReferenceGuards.key(original),
            ReferenceGuards.key(decode(Expr.Ext(Expr.Trunc(load, 2), false, 8))))
    }

    @Test fun guardsCannotCrossDifferentLoadedObjects() {
        val other = Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4)
        assertNotEquals(ReferenceGuards.key(decode(Expr.Ext(load, false, 8))),
            ReferenceGuards.key(decode(Expr.Ext(other, false, 8))))
    }

    @Test fun unanimousPhiCopiesRetainTheOriginalObjectGuard() {
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        val phi = SsaValue(8, Loc.Reg("rsi"), 8, 30, 30).apply {
            phiInputs = linkedMapOf(10L to entry, 20L to copied(entry))
        }
        assertEquals(entry, ReferenceGuards.key(Expr.Use(phi)))
        phi.phiInputs!![20L] = Expr.Entry(Loc.Reg("rdx"), 8)
        assertNotEquals(entry, ReferenceGuards.key(Expr.Use(phi)))
    }

    @Test fun mergingOriginalAndDwordSpillReloadRetainsTheHubGuard() {
        val original = Expr.Ext(load, false, 8)
        val reloaded = Expr.Ext(copied(Expr.Trunc(copied(original), 4)), false, 8)
        val phi = SsaValue(9, Loc.Reg("rdx"), 8, 40, 40).apply {
            phiInputs = linkedMapOf(10L to copied(original), 20L to copied(reloaded), 30L to original)
        }
        assertEquals(ReferenceGuards.key(decode(original)), ReferenceGuards.key(decode(Expr.Use(phi))))
    }

    @Test fun aPhiWithDifferentOrLossyReferenceInputsCannotInheritTheGuard() {
        val original = Expr.Ext(load, false, 8)
        val other = Expr.Ext(Expr.Load(Expr.Entry(Loc.Reg("rsi"), 8), 4), false, 8)
        for (input in listOf(other, Expr.Ext(load, true, 8), Expr.Ext(Expr.Trunc(load, 2), false, 8))) {
            val phi = SsaValue(9, Loc.Reg("rdx"), 8, 40, 40).apply {
                phiInputs = linkedMapOf(10L to original, 20L to input)
            }
            assertNotEquals(ReferenceGuards.key(decode(original)), ReferenceGuards.key(decode(Expr.Use(phi))))
        }
    }

    @Test fun recursiveSpillPhiDoesNotAcquireAnUnprovedOrigin() {
        val original = Expr.Ext(load, false, 8)
        val phi = SsaValue(9, Loc.Reg("rdx"), 8, 40, 40)
        phi.phiInputs = linkedMapOf(10L to original,
            20L to Expr.Ext(Expr.Trunc(copied(Expr.Use(phi)), 4), false, 8))
        assertNotEquals(ReferenceGuards.key(decode(original)), ReferenceGuards.key(decode(Expr.Use(phi))))
    }
}
