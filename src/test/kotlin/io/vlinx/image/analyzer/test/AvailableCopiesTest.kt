package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class AvailableCopiesTest {
    private fun value(id: Int, width: Int = 8) = SsaValue(id, Loc.Reg("rax"), width, id.toLong(), id.toLong())

    @Test fun reloadAfterAllocationUsesThePreviouslySavedValue() {
        val saved = value(1, 4)
        val reload = value(2).also { it.def = Expr.Ext(Expr.Use(saved), false, 8) }
        val merge = value(3).also { it.phiInputs = mutableMapOf(1L to Expr.Use(reload)) }
        val stored = Expr.Trunc(Expr.Use(merge), 4)
        assertEquals(Expr.Trunc(Expr.Ext(Expr.Use(saved), false, 8), 4),
            AvailableCopies.before(stored) { it === saved })
    }

    @Test fun everyIncomingPathMustProveTheSameEarlierValue() {
        val first = value(1); val other = value(2)
        val copy = value(3).also { it.def = Expr.Use(first) }
        val merge = value(4).also { it.phiInputs = mutableMapOf(1L to Expr.Use(first), 2L to Expr.Use(copy)) }
        assertEquals(Expr.Use(first), AvailableCopies.before(Expr.Use(merge)) { it === first || it === other })
        merge.phiInputs!![2L] = Expr.Use(other)
        assertNull(AvailableCopies.before(Expr.Use(merge)) { it === first || it === other })
    }

    @Test fun laterMemoryReadsCallsAndComputationsCannotBeHoisted() {
        val base = value(1)
        val later = value(2)
        for (definition in listOf(Expr.Load(Expr.Use(base), 4),
            Expr.CallResult(CallSite(10, 20, null), Loc.Reg("rax"), 8),
            Expr.Binary(BinOp.ADD, Expr.Use(base), Expr.Const(1, 8), 8))) {
            later.def = definition
            assertNull(AvailableCopies.before(Expr.Use(later)) { it === base })
        }
        // An earlier read is retained as a value; it is not re-evaluated.
        assertEquals(Expr.Use(later), AvailableCopies.before(Expr.Use(later)) { it === later })
    }

    @Test fun copyCyclesRemainUnknown() {
        val a = value(1); val b = value(2)
        a.def = Expr.Use(b); b.def = Expr.Use(a)
        assertNull(AvailableCopies.before(Expr.Use(a)) { false })
    }
}
