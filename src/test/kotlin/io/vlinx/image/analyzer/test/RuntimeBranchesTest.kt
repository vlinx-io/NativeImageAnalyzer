package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class RuntimeBranchesTest {
    private val condition = Expr.Const(1, 1)
    private fun graph(): SsaFunction {
        val block = SsaBlock(10, listOf(10, 11, 12, 13))
        block.stmts.add(Stmt.Branch(10, condition, 100, 11))
        block.stmts.add(Stmt.Branch(13, condition, 20, 30))
        block.succ.addAll(listOf(20, 30))
        return SsaFunction(10, linkedMapOf(10L to block, 20L to SsaBlock(20, listOf(20)), 30L to SsaBlock(30, listOf(30))), emptyList(), emptyList())
    }

    @Test fun embeddedRuntimeExitIsRemovedButUserTerminatorRemains() {
        val g = graph()
        RuntimeBranches.stripEmbedded(g, 10) { if (it == 100L) 100 else 10 }
        assertEquals(listOf(13L), g.blocks.getValue(10).stmts.map { it.address })
        assertEquals(setOf(20L, 30L), g.blocks.getValue(10).succ)
    }

    @Test fun unknownOrSameMethodTargetCannotBeDiscarded() {
        for (owner in listOf(null, 10L)) {
            assertFailsWith<CorePipeline.Unsupported> { RuntimeBranches.stripEmbedded(graph(), 10) { owner } }
        }
        assertFailsWith<CorePipeline.Unsupported> { RuntimeBranches.stripEmbedded(graph(), null) { 100 } }
    }

    @Test fun explicitEntryNullChecksKeepTheirExactFailureEdgeAfterCopies() {
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        val spill = SsaValue(1, Loc.Slot(16), 8, 0, 1).also { it.def = entry }
        val reload = SsaValue(2, Loc.Reg("rbx"), 8, 0, 2).also { it.def = Expr.Use(spill) }
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        for ((a, b) in listOf(Expr.Use(reload) to heap, heap to Expr.Use(reload))) {
            val flags = Expr.Flags(FlagKind.CMP, a, b, 8)
            assertEquals(20L, RuntimeBranches.entryNullSuccessor(Stmt.Branch(10, Expr.Cond(Cc.E, flags), 20, 30)))
            assertEquals(30L, RuntimeBranches.entryNullSuccessor(Stmt.Branch(10, Expr.Cond(Cc.NE, flags), 20, 30)))
        }
    }

    @Test fun truncatedComputedAndNonEntryValuesDoNotEstablishAnEntryGuard() {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val entry = Expr.Entry(Loc.Reg("rdi"), 8)
        for (value in listOf(Expr.Trunc(entry, 4), Expr.Entry(Loc.Reg("rax"), 8),
                Expr.Binary(BinOp.ADD, entry, Expr.Const(4, 8), 8), Expr.Const(0, 8))) {
            assertNull(RuntimeBranches.entryNullSuccessor(Stmt.Branch(10,
                Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, value, heap, 8)), 20, 30)))
        }
        for ((kind, width, cc) in listOf(Triple(FlagKind.TEST, 8, Cc.E), Triple(FlagKind.CMP, 4, Cc.E), Triple(FlagKind.CMP, 8, Cc.B)))
            assertNull(RuntimeBranches.entryNullSuccessor(Stmt.Branch(10, Expr.Cond(cc, Expr.Flags(kind, entry, heap, width)), 20, 30)))
    }
}
