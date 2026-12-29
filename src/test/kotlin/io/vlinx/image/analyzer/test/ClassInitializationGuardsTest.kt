package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ClassInitializationGuardsTest {
    private val load = Expr.Load(Expr.Entry(Loc.Reg("r14"), 8), 4)
    private val constant = Expr.Const(123, 4)
    private fun branch(cc: Cc, a: Expr = load, b: Expr = constant, kind: FlagKind = FlagKind.CMP) =
        Stmt.Branch(0, Expr.Cond(cc, Expr.Flags(kind, a, b, 4)), 1, 2)

    @Test fun onlyProvenStateEqualitySelectsTheNotInitializedPath() {
        fun info(a: Expr.Load, b: Expr.Const) = 7L.takeIf { a == load && b == constant }
        assertEquals(ClassInitializationGuards.Guard(7, 1, 2), ClassInitializationGuards.guard(branch(Cc.NE), ::info))
        assertEquals(ClassInitializationGuards.Guard(7, 2, 1), ClassInitializationGuards.guard(branch(Cc.E, constant, load), ::info))
        assertNull(ClassInitializationGuards.guard(branch(Cc.NE)) { _, _ -> null })
        assertNull(ClassInitializationGuards.guard(branch(Cc.L), ::info))
        assertNull(ClassInitializationGuards.guard(branch(Cc.NE, kind = FlagKind.TEST), ::info))
    }

    @Test fun optionalBarrierMustRejoinWithoutExtraEffects() {
        val steps = mapOf(
            1L to ClassInitializationGuards.Step(3, listOf(7), true),
            2L to ClassInitializationGuards.Step(3, emptyList(), true),
            3L to ClassInitializationGuards.Step(null, emptyList(), false))
        assertTrue(ClassInitializationGuards.optionalCallPath(1, 2, 7, steps))
        assertFalse(ClassInitializationGuards.optionalCallPath(1, 2, 8, steps))
        assertFalse(ClassInitializationGuards.optionalCallPath(1, 2, 7, steps + (1L to steps.getValue(1).copy(transparent = false))))
        assertFalse(ClassInitializationGuards.optionalCallPath(1, 2, 7, steps + (1L to steps.getValue(1).copy(calls = listOf(7, 7)))))
        assertFalse(ClassInitializationGuards.optionalCallPath(1, 2, 7, steps + (1L to steps.getValue(1).copy(calls = emptyList()))))
    }

    @Test fun nonJoiningPathsAndCyclesAreNotInitializationDiamonds() {
        val steps = mapOf(
            1L to ClassInitializationGuards.Step(4, listOf(7), true),
            2L to ClassInitializationGuards.Step(3, emptyList(), true),
            3L to ClassInitializationGuards.Step(null, emptyList(), false),
            4L to ClassInitializationGuards.Step(1, emptyList(), true))
        assertFalse(ClassInitializationGuards.optionalCallPath(1, 2, 7, steps))
        assertFalse(ClassInitializationGuards.optionalCallPath(3, 3, 7, steps))
    }
}
