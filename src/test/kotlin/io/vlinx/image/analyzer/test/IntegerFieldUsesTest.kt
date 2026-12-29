package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class IntegerFieldUsesTest {
    private val address = Expr.Entry(Loc.Reg("rdi"), 8)
    private val load = Expr.Load(address, 4)
    private fun value(id: Int, width: Int = 8) = SsaValue(id, Loc.Reg("rax"), width, id.toLong(), id.toLong())

    @Test fun integerDemandTraversesLoopPhiAndDwordSpillWithoutUnrolling() {
        val read = value(1).also { it.def = Expr.Ext(load, false, 8) }
        val loop = value(2)
        val sum = value(3).also { it.def = Expr.Ext(Expr.Binary(BinOp.ADD,
            Expr.Trunc(Expr.Use(loop), 4), Expr.Trunc(Expr.Use(read), 4), 4), false, 8) }
        loop.phiInputs = mutableMapOf(0L to Expr.Const(0, 8), 3L to Expr.Use(sum))
        val spill = value(4, 4).also { it.def = Expr.Trunc(Expr.Use(loop), 4) }
        val reload = value(5).also { it.def = Expr.Ext(Expr.Use(spill), false, 8) }
        assertEquals(setOf(IntegerFieldUses.Read(load, 1)), IntegerFieldUses.reads(Expr.Use(reload), 5))
    }

    @Test fun identicalLoadsInDifferentTypeGuardBranchesRetainTheirBlocks() {
        val join = value(3).also { it.phiInputs = mutableMapOf(1L to load, 2L to load) }
        assertEquals(setOf(IntegerFieldUses.Read(load, 1), IntegerFieldUses.Read(load, 2)),
            IntegerFieldUses.reads(Expr.Use(join), 3))
    }

    @Test fun pointerDecodesAddressesAndConversionsDoNotSupplyIntegerFields() {
        val decoded = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("r14"), 8),
            Expr.Binary(BinOp.MUL, Expr.Ext(load, false, 8), Expr.Const(8, 8), 8), 8)
        assertTrue(IntegerFieldUses.reads(Expr.Trunc(decoded, 4), 1).isEmpty())
        val outer = Expr.Load(decoded, 4)
        assertEquals(setOf(IntegerFieldUses.Read(outer, 1)), IntegerFieldUses.reads(outer, 1))
        assertTrue(IntegerFieldUses.reads(Expr.Ext(Expr.Trunc(load, 1), false, 8), 1).isEmpty())
        assertTrue(IntegerFieldUses.reads(Expr.Load(address, 8), 1).isEmpty())
        assertTrue(IntegerFieldUses.reads(Expr.Float("f2i", listOf(load), 4), 1).isEmpty())
    }

    @Test fun independentIntegerUseResolvesAnUnknownWriteButNotConflictingStorage() {
        for (stores in listOf(emptyList(), listOf("?"), listOf("?", "const"), listOf("?", "int")))
            assertEquals("int", IntegerFieldUses.fieldType(4, stores, setOf("plain"), setOf("int")))
        for (other in listOf("ref?", "java.lang.Object", "float", "long"))
            assertNull(IntegerFieldUses.fieldType(4, listOf("?", other), setOf("plain"), setOf("int")))
        for (kind in listOf("ref", "fp"))
            assertNull(IntegerFieldUses.fieldType(4, listOf("?"), setOf("plain", kind), setOf("int")))
        assertNull(IntegerFieldUses.fieldType(4, listOf("?"), setOf("plain"), emptySet()))
        assertNull(IntegerFieldUses.fieldType(4, listOf("?"), setOf("plain"), setOf("int", "char")))
        assertNull(IntegerFieldUses.fieldType(8, listOf("?"), setOf("plain"), setOf("int")))
        assertNull(IntegerFieldUses.fieldType(4, listOf("?"), emptySet(), setOf("int")))
    }
}
