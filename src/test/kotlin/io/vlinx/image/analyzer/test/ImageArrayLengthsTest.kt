package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ImageArrayLengthsTest {
    private fun fixture(): SsaFunction {
        val blocks = (0L..3L).associateWith { SsaBlock(it, emptyList()) }
        blocks.getValue(0).succ.addAll(listOf(1, 2))
        for (b in listOf(1L, 2L)) {
            blocks.getValue(b).pred.add(0)
            blocks.getValue(b).succ.add(3)
        }
        val join = blocks.getValue(3)
        join.pred.addAll(listOf(1, 2))
        fun address(offset: Long) = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("r14"), 8), Expr.Const(offset, 8), 8)
        val pointer = SsaValue(0, Loc.Reg("rax"), 8, 3, 3)
        pointer.phiInputs = mutableMapOf(1L to address(32), 2L to address(64))
        join.phis.add(pointer)
        val length = SsaValue(1, Loc.Reg("rcx"), 4, 3, 4)
        length.def = Expr.Load(Expr.Binary(BinOp.ADD, Expr.Use(pointer), Expr.Const(4, 8), 8), 4)
        join.stmts.add(Stmt.Assign(length))
        return SsaFunction(0, blocks, listOf(pointer, length), emptyList())
    }

    @Test fun differingKnownLengthsKeepTheOriginalPredecessorSelection() {
        val f = fixture()
        val result = ImageArrayLengths.fold(f) { mapOf(32L to 3, 64L to 11)[it] }
        val use = assertIs<Expr.Use>(f.values[1].def)
        assertEquals(4, use.width)
        assertEquals<Map<Long, Expr>?>(mapOf(1L to Expr.Const(3, 4), 2L to Expr.Const(11, 4)), use.value.phiInputs)
        assertTrue(use.value in result.blocks.getValue(3).phis)
        assertEquals(3, result.values.size)
    }

    @Test fun retiredValuesCannotRecreatePhiNodesInDeletedBlocks() {
        val f = fixture()
        val load = f.values[1].def
        // 区域合并移除了汇合块，但保留了值表，后续剪枝才清理这些死值。
        for (b in listOf(1L, 2L)) f.blocks.getValue(b).succ.clear()
        val collapsed = SsaFunction(f.entry, f.blocks - 3L, f.values, f.unsupported)
        val result = ImageArrayLengths.fold(collapsed) { mapOf(32L to 3, 64L to 11)[it] }
        assertEquals(load, f.values[1].def)
        assertEquals(2, result.values.size)
        assertTrue(result.blocks.values.all { it.phis.isEmpty() })
    }

    @Test fun unknownArrayOnOneIncomingEdgePreventsFolding() {
        val f = fixture()
        val load = f.values[1].def
        val result = ImageArrayLengths.fold(f) { if (it == 32L) 3 else null }
        assertEquals(load, f.values[1].def)
        assertEquals(2, result.values.size)
        assertEquals(1, result.blocks.getValue(3).phis.size)
    }
}
