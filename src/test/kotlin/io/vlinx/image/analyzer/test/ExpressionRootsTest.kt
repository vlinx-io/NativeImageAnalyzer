package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ExpressionRootsTest {
    private fun value(id: Int) = SsaValue(id, Loc.Reg("rax"), 8, id.toLong(), id.toLong())

    @Test fun indirectPhiCycleRetainsUnknownOrigin() {
        val a = value(1); val b = value(2)
        a.phiInputs = mutableMapOf(0L to Expr.Const(11, 8), 2L to Expr.Use(b))
        b.phiInputs = mutableMapOf(0L to Expr.Const(22, 8), 1L to Expr.Use(a))
        val roots = ExpressionRoots()
        repeat(2) {
            assertEquals(Expr.Use(a), roots.resolve(Expr.Use(a)))
            assertEquals(Expr.Use(b), roots.resolve(Expr.Use(b)))
        }
    }

    @Test fun sharedAcyclicInputsAndDirectSelfEdgeStillResolve() {
        val a = value(1); val b = value(2); val c = value(3)
        a.def = Expr.Const(9, 8); b.def = Expr.Use(a)
        c.phiInputs = mutableMapOf(0L to Expr.Use(a), 1L to Expr.Use(b), 2L to Expr.Use(c))
        assertEquals(Expr.Const(9, 8), ExpressionRoots().resolve(Expr.Use(c)))
    }

    @Test fun repeatedDiamondJoinsResolveWithoutExpandingEveryPath() {
        var nextId = 1
        fun leaf() = value(nextId++).also {
            it.def = Expr.Select(Expr.Unknown("condition", 1), Expr.Const(9, 8), Expr.Const(0, 8), 8)
        }
        var left = leaf(); var right = leaf()
        repeat(28) {
            val inputs = mutableMapOf(0L to Expr.Use(left), 1L to Expr.Use(right))
            left = value(nextId++).also { it.phiInputs = inputs.toMutableMap() }
            right = value(nextId++).also { it.phiInputs = inputs.toMutableMap() }
        }
        var selections = 0
        val roots = ExpressionRoots {
            // Fail quickly on repeated expansion, without a wall-clock timeout.
            assertTrue(++selections <= 128, "Shared SSA inputs were expanded repeatedly")
            it.yes
        }
        assertEquals(Expr.Const(9, 8), roots.resolve(Expr.Use(left)))
        assertEquals(2, selections)
    }

    @Test fun laterQueriesObserveChangedDefinitions() {
        val a = value(1); val b = value(2)
        a.def = Expr.Const(9, 8)
        b.phiInputs = mutableMapOf(0L to Expr.Use(a), 1L to Expr.Use(a))
        val roots = ExpressionRoots()
        assertEquals(Expr.Const(9, 8), roots.resolve(Expr.Use(b)))
        a.def = Expr.Const(11, 8)
        assertEquals(Expr.Const(11, 8), roots.resolve(Expr.Use(b)))
        b.phiInputs!![1L] = Expr.Const(22, 8)
        assertEquals(Expr.Use(b), roots.resolve(Expr.Use(b)))
    }

    @Test fun sharedCyclicDiamondsStopWithoutExpandingEveryPath() {
        var id = 1
        val cycle = value(id++)
        val back = value(id++)
        cycle.phiInputs = mutableMapOf(0L to Expr.Use(back), 1L to Expr.Const(9, 8))
        back.def = Expr.Use(cycle)
        var left = cycle
        var right = value(id++).also { it.def = Expr.Use(cycle) }
        repeat(28) {
            val inputs = mutableMapOf(0L to Expr.Use(left), 1L to Expr.Use(right))
            left = value(id++).also { it.phiInputs = inputs.toMutableMap() }
            right = value(id++).also { it.phiInputs = inputs.toMutableMap() }
        }
        // Visit a callback on every edge so exponential expansion fails
        // deterministically, without depending on machine speed.
        val values = mutableListOf(left, right, cycle, back)
        val seen = HashSet<SsaValue>()
        while (values.isNotEmpty()) {
            val v = values.removeAt(values.lastIndex)
            if (!seen.add(v)) continue
            v.phiInputs?.replaceAll { _, input ->
                (input as? Expr.Use)?.value?.let(values::add)
                Expr.Select(Expr.Unknown("edge", 1), input, input, 8)
            }
            (v.def as? Expr.Use)?.value?.let(values::add)
        }
        var selections = 0
        val roots = ExpressionRoots {
            assertTrue(++selections <= 128, "Cyclic shared inputs expanded repeatedly")
            it.yes
        }
        assertEquals(Expr.Use(left), roots.resolve(Expr.Use(left)))
        cycle.phiInputs = mutableMapOf(0L to Expr.Const(13, 8))
        selections = 0
        assertEquals(Expr.Const(13, 8), roots.resolve(Expr.Use(left)))
    }

    @Test fun selectionCallbacksShareCycleDetectionAndReleaseFailedQueries() {
        val a = value(1)
        a.def = Expr.Select(Expr.Unknown("condition", 1), Expr.Use(a), Expr.Const(0, 8), 8)
        var selections = 0
        var fail = false
        lateinit var roots: ExpressionRoots
        roots = ExpressionRoots {
            assertTrue(++selections <= 8, "Reentrant selection lost its cycle guard")
            check(!fail)
            roots.resolve(it.yes)
        }
        assertEquals(Expr.Use(a), roots.resolve(Expr.Use(a)))
        fail = true
        assertFailsWith<IllegalStateException> { roots.resolve(Expr.Use(a)) }
        a.def = Expr.Const(17, 8)
        assertEquals(Expr.Const(17, 8), roots.resolve(Expr.Use(a)))
    }
}
