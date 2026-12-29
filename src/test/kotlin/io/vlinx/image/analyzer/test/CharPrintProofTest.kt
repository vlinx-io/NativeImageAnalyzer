package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class CharPrintProofTest {
    private class Fixture(val input: Expr = Expr.Entry(Loc.Reg("rdi"), 8)) {
        val latin = CallSite(11, 100, null).also { it.env = mapOf(Loc.Reg("rsi") to Expr.Const(1, 8)) }
        val utf = CallSite(21, 100, null).also { it.env = mapOf(Loc.Reg("rsi") to Expr.Const(2, 8)) }
        val entry = SsaBlock(0, emptyList())
        val left = SsaBlock(10, emptyList()).also { it.idom = 0; it.pred.add(0); it.succ.add(30) }
        val right = SsaBlock(20, emptyList()).also { it.idom = 0; it.pred.add(0); it.succ.add(30) }
        val join = SsaBlock(30, emptyList()).also { it.idom = 0; it.pred.addAll(listOf(10, 20)) }
        fun ref(site: CallSite) = Expr.CallResult(site, Loc.Reg("rax"), 8)
        val array = SsaValue(1, Loc.Slot(0), 8, 30, 30).also { it.phiInputs = linkedMapOf(10L to ref(latin), 20L to ref(utf)) }
        val coder = SsaValue(2, Loc.Slot(8), 4, 30, 30).also { it.phiInputs = linkedMapOf(10L to Expr.Const(0, 4), 20L to Expr.Const(1, 4)) }
        init {
            val test = Expr.Flags(FlagKind.TEST, Expr.Ext(Expr.Trunc(input, 2), false, 4), Expr.Const(-256, 4), 4)
            entry.succ.addAll(listOf(10, 20)); entry.stmts.add(Stmt.Branch(0, Expr.Cond(Cc.NE, test), 20, 10))
            for ((block, site, width) in listOf(Triple(left, latin, 1), Triple(right, utf, 2))) {
                block.stmts.add(Stmt.Call(site.address, site))
                block.stmts.add(Stmt.Store(site.address + 1, Expr.Binary(BinOp.ADD, ref(site), Expr.Const(8, 8), 8), Expr.Trunc(input, width), width))
            }
            join.phis.addAll(listOf(array, coder))
        }
        val graph get() = SsaFunction(0, listOf(entry, left, right, join).associateBy { it.start }, listOf(array, coder), emptyList())
        fun prove() = CharPrintProof.character(graph, Expr.Use(array), Expr.Trunc(Expr.Use(coder), 1)) { "byte[]" }
    }
    @Test fun bothEncodingsProveOneOriginalCodeUnit() {
        val f = Fixture(); val p = assertNotNull(f.prove())
        assertEquals(f.input, p.value); assertEquals(setOf(f.latin, f.utf), p.buffers); assertEquals(2, p.stores.size)
    }
    @Test fun wrongBranchEncodingLengthAndSourceAreRejected() {
        Fixture().also { val b = it.entry.stmts[0] as Stmt.Branch; it.entry.stmts[0] = b.copy(taken = 10, fallthrough = 20); assertNull(it.prove()) }
        Fixture().also { it.coder.phiInputs!![20] = Expr.Const(0, 4); assertNull(it.prove()) }
        Fixture().also { it.latin.env = mapOf(Loc.Reg("rsi") to Expr.Const(2, 8)); assertNull(it.prove()) }
        Fixture().also { val st = it.right.stmts.last() as Stmt.Store; it.right.stmts[1] = st.copy(value = Expr.Trunc(Expr.Entry(Loc.Reg("rsi"), 8), 2)); assertNull(it.prove()) }
        Fixture().also { val st = it.left.stmts.last() as Stmt.Store; it.left.stmts.add(st.copy(address = 13)); assertNull(it.prove()) }
    }
    @Test fun byteTruncationCannotProveACharacterAndMissingGuardFails() {
        assertNull(CharPrintProof.low(Expr.Ext(Expr.Trunc(Expr.Entry(Loc.Reg("rdi"), 8), 1), false, 8), 2))
        Fixture().also { it.entry.stmts.clear(); assertNull(it.prove()) }
        Fixture().also { it.right.idom = null; assertNull(it.prove()) }
    }
    @Test fun aStaticCallInsideACycleCannotReplaceAllIterations() {
        val f = Fixture(); val g = f.graph
        assertTrue(CharPrintProof.acyclic(g, g.blocks.keys))
        f.join.succ.add(0)
        assertFalse(CharPrintProof.acyclic(g, g.blocks.keys))
        assertTrue(CharPrintProof.acyclic(g, setOf(10, 20, 30)))
    }

    @Test fun capturedMemoryReadIsKeptAsAnEvaluatedValue() {
        val address = Expr.Entry(Loc.Reg("rsi"), 8)
        val captured = SsaValue(10, Loc.Reg("rax"), 8, 0, 1).also {
            it.def = Expr.Ext(Expr.Load(address, 4), false, 8)
        }
        val alias = SsaValue(11, Loc.Slot(16), 8, 0, 2).also { it.def = Expr.Use(captured) }
        val f = Fixture(Expr.Use(alias))
        assertEquals(Expr.Use(captured), assertNotNull(f.prove()).value)
    }

    @Test fun separateReadsOfTheSameAddressCannotProveOneCharacter() {
        val address = Expr.Entry(Loc.Reg("rsi"), 8)
        fun read(id: Int) = SsaValue(id, Loc.Reg("rax"), 8, 0, id.toLong()).also {
            it.def = Expr.Ext(Expr.Load(address, 4), false, 8)
        }
        val first = read(10); val later = read(11)
        val f = Fixture(Expr.Use(first))
        val st = f.right.stmts.last() as Stmt.Store
        f.right.stmts[1] = st.copy(value = Expr.Trunc(Expr.Use(later), 2))
        assertNull(f.prove())
    }

}
