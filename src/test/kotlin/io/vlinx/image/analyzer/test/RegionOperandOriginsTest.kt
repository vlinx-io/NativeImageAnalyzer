package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class RegionOperandOriginsTest {
    private fun value(id: Int, width: Int = 8) = SsaValue(id, Loc.Reg("rax"), width, id.toLong(), id.toLong())

    @Test fun spillAndSingleInputPhiRetainTheBusinessJoinAsTheOrigin() {
        val computed = value(1).also { it.def = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("rdi"), 8), Expr.Const(7, 8), 8) }
        val join = value(2).also { it.phiInputs = mutableMapOf(0L to Expr.Const(0, 8), 1L to Expr.Use(computed)) }
        val spill = value(3, 4).also { it.def = Expr.Trunc(Expr.Use(join), 4) }
        val reload = value(4).also { it.def = Expr.Ext(Expr.Use(spill), false, 8) }
        val forwarded = value(5).also { it.phiInputs = mutableMapOf(4L to Expr.Use(reload)) }
        assertEquals(Expr.Ext(Expr.Trunc(Expr.Use(join), 4), false, 8), RegionOperandOrigins.resolve(Expr.Use(forwarded)))
        assertEquals(Expr.Use(join), RegionOperandOrigins.resolve(Expr.Use(join)))
        assertEquals(Expr.Use(computed), RegionOperandOrigins.resolve(Expr.Use(computed)))
    }

    @Test fun equivalentCopyPathsResolveButDifferentValuesKeepTheirPhi() {
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        val a = value(1).also { it.def = entry }
        val b = value(2).also { it.def = Expr.Use(a) }
        val join = value(3).also { it.phiInputs = mutableMapOf(0L to Expr.Use(a), 1L to Expr.Use(b)) }
        assertEquals(entry, RegionOperandOrigins.resolve(Expr.Use(join)))
        b.def = Expr.Const(42, 8)
        assertEquals(Expr.Use(join), RegionOperandOrigins.resolve(Expr.Use(join)))
    }

    @Test fun readsAndCalculationsAreNeverMovedOutOfTheirExecutionPoint() {
        val address = Expr.Entry(Loc.Reg("rdi"), 8)
        val read = value(1, 4).also { it.def = Expr.Load(address, 4) }
        val copy = value(2, 4).also { it.def = Expr.Use(read) }
        assertEquals(Expr.Use(read), RegionOperandOrigins.resolve(Expr.Use(copy)))
        val computed = value(3, 4).also { it.def = Expr.Binary(BinOp.ADD, Expr.Use(copy), Expr.Const(1, 4), 4) }
        assertEquals(Expr.Use(computed), RegionOperandOrigins.resolve(Expr.Use(computed)))
    }

    @Test fun castsKeepTheirWidthAndSignedness() {
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        val narrow = value(1, 1).also { it.def = Expr.Trunc(entry, 1) }
        for (signed in listOf(false, true)) {
            val wide = value(2).also { it.def = Expr.Ext(Expr.Use(narrow), signed, 8) }
            assertEquals(Expr.Ext(Expr.Trunc(entry, 1), signed, 8), RegionOperandOrigins.resolve(Expr.Use(wide)))
        }
    }

    @Test fun cyclicCopiesAndPhisRemainUnresolved() {
        val a = value(1); val b = value(2)
        a.phiInputs = mutableMapOf(0L to Expr.Const(1, 8), 1L to Expr.Use(b))
        b.def = Expr.Use(a)
        assertEquals(Expr.Use(a), RegionOperandOrigins.resolve(Expr.Use(a)))
        assertEquals(Expr.Use(b), RegionOperandOrigins.resolve(Expr.Use(b)))
    }
}
