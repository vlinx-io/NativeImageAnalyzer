package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class HubSlotEqualityTest {
    private val load = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 2)
    private fun check(a: Expr, k: Long, width: Int = 4, cc: Cc = Cc.E) =
        HubSlotEquality.match(Expr.Flags(FlagKind.CMP, a, Expr.Const(k, width), width), cc) { it }

    @Test fun equalityAndInequalityUseTheSameUnsignedSlotPredicate() {
        for (cc in listOf(Cc.E, Cc.NE)) {
            assertEquals(HubSlotEquality.Match(load, 2011), check(load, 2011, 2, cc))
            assertEquals(HubSlotEquality.Match(load, 2011), check(Expr.Ext(load, false, 4), 2011, 4, cc))
        }
    }

    @Test fun comparisonWidthDeterminesWhetherAllOnesIsAValidSlotValue() {
        assertEquals(HubSlotEquality.Match(load, 65535), check(load, -1, 2))
        assertNull(check(Expr.Ext(load, false, 4), -1, 4))
        assertNull(check(Expr.Ext(load, false, 8), 65536, 8))
    }

    @Test fun rejectNarrowedSignedArithmeticAndNonEqualityReads() {
        assertNull(check(Expr.Ext(Expr.Trunc(load, 1), false, 4), 5))
        assertNull(check(Expr.Ext(load, true, 4), 5))
        assertNull(check(Expr.Binary(BinOp.ADD, load, Expr.Const(1, 2), 2), 5))
        assertNull(check(load, 5, 2, Cc.B))
        assertNull(check(Expr.Load(load.address, 4), 5))
    }

    @Test fun losslessCopiesAndSwappedEqualityKeepTheSlot() {
        val copied = Expr.Trunc(Expr.Ext(load, false, 8), 4)
        val flags = Expr.Flags(FlagKind.CMP, Expr.Const(7, 4), copied, 4)
        assertEquals(HubSlotEquality.Match(load, 7), HubSlotEquality.match(flags, Cc.E) { it })
        assertNull(HubSlotEquality.match(flags.copy(kind = FlagKind.TEST), Cc.E) { it })
    }
}
