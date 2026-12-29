package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class TailMergeStrictTest {
    private class Fixture(differentStores: Boolean = false, earlyRead: Boolean = false, copiedEdge: Boolean = false) {
        val allocation = CallSite(1, 100, null)
        val first = CallSite(11, 200, null)
        val second = CallSite(21, 200, null)
        val address = Expr.Entry(Loc.Reg("rdi"), 8)
        val a = SsaValue(1, Loc.Reg("rax"), 4, 12, 12).also { it.def = Expr.Load(address, 4) }
        val b = SsaValue(2, Loc.Reg("rax"), 4, if (earlyRead) 20 else 22, if (earlyRead) 20 else 22).also { it.def = Expr.Load(address, 4) }
        val entry = SsaBlock(0, listOf(0, 1)).also {
            it.stmts.add(Stmt.Call(1, allocation)); it.succ.addAll(listOf(10, 20))
            it.stmts.add(Stmt.Branch(0, condition(Expr.Entry(Loc.Reg("rsi"), 4)), 10, 20))
        }
        val left = SsaBlock(10, listOf(10, 11)).also {
            it.pred.add(0); it.succ.add(12); it.stmts.add(Stmt.Call(11, first))
        }
        val right = SsaBlock(20, listOf(20, 21)).also {
            it.pred.add(0); it.succ.add(22)
            if (earlyRead) it.stmts.add(Stmt.Assign(b))
            it.stmts.add(Stmt.Call(21, second))
        }
        val afterA = SsaBlock(12, listOf(12, 13, 14)).also { it.pred.add(10); it.stmts.add(Stmt.Assign(a)); it.succ.addAll(listOf(40, 50)) }
        val afterB = SsaBlock(22, listOf(22, 23, 24)).also {
            it.pred.add(20); if (!earlyRead) it.stmts.add(Stmt.Assign(b)); it.succ.addAll(listOf(40, 50))
        }
        val returns = listOf(40L, 50L).map { at ->
            val phi = SsaValue(at.toInt(), Loc.Reg("rax"), 4, at, at).also {
                it.phiInputs = linkedMapOf(12L to Expr.Use(a), 22L to Expr.Use(b))
            }
            SsaBlock(at, listOf(at)).also {
                it.pred.addAll(listOf(12, 22)); it.phis.add(phi)
                it.stmts.add(Stmt.Return(at, mapOf(Loc.Reg("rax") to Expr.Use(phi))))
            }
        }
        val edgeCopy = SsaValue(3, Loc.Reg("rsi"), 4, 30, 30).also { it.def = Expr.Use(b) }
        val edge = SsaBlock(30, listOf(30)).also {
            it.pred.add(22); it.succ.add(50); it.stmts.add(Stmt.Assign(edgeCopy))
        }
        val extra = if (copiedEdge) listOf(edge) else emptyList()
        init {
            if (differentStores) {
                val target = Expr.Binary(BinOp.ADD, Expr.CallResult(allocation, Loc.Reg("rax"), 8), Expr.Const(4, 8), 8)
                afterA.stmts.add(Stmt.Store(13, target, Expr.Const(1, 4), 4))
                afterB.stmts.add(Stmt.Store(23, target, Expr.Const(2, 4), 4))
            }
            afterA.stmts.add(Stmt.Branch(14, condition(Expr.Use(a)), 40, 50))
            afterB.stmts.add(Stmt.Branch(24, condition(Expr.Use(b)), 40, 50))
            if (copiedEdge) {
                afterB.succ.remove(50); afterB.succ.add(30)
                afterB.stmts[afterB.stmts.lastIndex] = Stmt.Branch(24, condition(Expr.Use(b)), 40, 30)
                returns.last().pred.remove(22); returns.last().pred.add(30)
                returns.last().phis.single().phiInputs!!.remove(22)
                returns.last().phis.single().phiInputs!![30] = Expr.Use(edgeCopy)
            }
        }
        val graph get() = SsaFunction(0, (listOf(entry, left, right, afterA, afterB) + returns + extra).associateBy { it.start },
            listOf(a, b) + returns.flatMap { it.phis } + if (extra.isNotEmpty()) listOf(edgeCopy) else emptyList(), emptyList())
        fun merge(): SsaFunction {
            val f = graph
            val merger = TailMerge({ false }, { emptyList() }, { if (it === allocation) "Object" else null }, compareAllStores = true)
            merger.computeDominators(f.entry, f.blocks)
            return merger.mergeTails(f, setOf(first, second), setOf(10, 20), emptyList()) ?: f
        }
        private fun condition(x: Expr) = Expr.Cond(Cc.E, Expr.Flags(FlagKind.TEST, x, Expr.Const(1, 4), 4))
    }

    @Test fun identicalPostCallReadsMergeWithoutRemovingEitherCall() {
        val f = Fixture(); val g = f.merge()
        val calls = g.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Call>() }.map { it.site }
        assertTrue(f.first in calls && f.second in calls)
        assertEquals(1, g.blocks.values.sumOf { b -> b.stmts.filterIsInstance<Stmt.Assign>().count { it.value.def is Expr.Load } })
    }

    @Test fun differentWritesToAFreshObjectRemainObservable() {
        val g = Fixture(differentStores = true).merge()
        val stores = g.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Store>() }
        assertEquals(setOf(Expr.Const(1, 4), Expr.Const(2, 4)), stores.map { it.value }.toSet())
        assertEquals(2, stores.size)
    }

    @Test fun aReadBeforeOneCallCannotBecomeAReadAfterIt() {
        val f = Fixture(earlyRead = true); val g = f.merge()
        assertEquals(2, g.blocks.values.sumOf { b -> b.stmts.filterIsInstance<Stmt.Assign>().count { it.value.def is Expr.Load } })
        val block = g.blocks.getValue(20)
        assertTrue(block.stmts.indexOfFirst { it is Stmt.Assign && it.value === f.b } < block.stmts.indexOfFirst { it is Stmt.Call && it.site === f.second })
    }

    @Test fun aRegisterCopyOnOnlyOneJoiningEdgeDoesNotPreventMerging() {
        val f = Fixture(copiedEdge = true); val g = f.merge()
        assertEquals(1, g.blocks.values.sumOf { b -> b.stmts.filterIsInstance<Stmt.Assign>().count { it.value.def is Expr.Load } })
        assertEquals(2, g.blocks.values.sumOf { b -> b.stmts.filterIsInstance<Stmt.Call>().count { it.site === f.first || it.site === f.second } })
    }

    @Test fun anAdditionalMemoryReadOnTheEdgeCannotBeDiscarded() {
        val f = Fixture(copiedEdge = true)
        f.edgeCopy.def = Expr.Load(f.address, 4)
        val g = f.merge()
        assertEquals(3, g.blocks.values.sumOf { b -> b.stmts.filterIsInstance<Stmt.Assign>().count { it.value.def is Expr.Load } })
    }
}
