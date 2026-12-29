package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class LocalZeroFieldsTest {
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private val allocation = CallSite(10, null, null)
    private val pointer = Expr.CallResult(allocation, Loc.Reg("rax"), 8)
    private fun address(offset: Long = 8) = Expr.Binary(BinOp.ADD, pointer, Expr.Const(offset, 8), 8)
    private val load = Expr.Load(address(), 4)
    private fun decode(e: Expr) = Expr.Binary(BinOp.ADD, heap, Expr.Binary(BinOp.MUL, Expr.Ext(e, false, 8), Expr.Const(8, 8), 8), 8)
    private fun encode(e: Expr) = Expr.Trunc(Expr.Binary(BinOp.SHR, Expr.Binary(BinOp.SUB, e, heap, 8), Expr.Const(3, 8), 8), 4)
    private fun fixture(vararg extra: Stmt): SsaFunction {
        val v = SsaValue(0, Loc.Reg("rsi"), 4, 0, 11).also { it.def = load }
        val b = SsaBlock(0, emptyList()).also { it.stmts.addAll(listOf(Stmt.Call(10, allocation), Stmt.Assign(v)) + extra) }
        return SsaFunction(0, mapOf(0L to b), listOf(v), emptyList())
    }
    private fun proven(f: SsaFunction, args: (CallSite) -> List<Expr> = { emptyList() }) = LocalZeroFields.loads(f, setOf(allocation), args)

    @Test fun freshDefaultAndSelfCopyPreserveZero() {
        assertEquals(setOf(load), proven(fixture()))
        assertEquals(setOf(load), proven(fixture(Stmt.Store(20, address(), encode(decode(load)), 4))))
    }

    @Test fun loopCarriedNullAndFieldReadPreserveTheInductiveInvariant() {
        val phi = SsaValue(1, Loc.Reg("rdi"), 8, 0, 0)
        phi.phiInputs = linkedMapOf(0L to heap, 1L to Expr.Use(phi), 2L to decode(load))
        assertEquals(setOf(load), proven(fixture(Stmt.Store(20, address(), encode(Expr.Use(phi)), 4))))
    }

    @Test fun nonzeroAndUnknownWritesAreNotFolded() {
        for (value in listOf(Expr.Const(1, 4), Expr.Entry(Loc.Reg("rdi"), 4), encode(pointer)))
            assertTrue(proven(fixture(Stmt.Store(20, address(), value, 4))).isEmpty())
    }

    @Test fun overlappingWriteAndUnknownIndexedWriteInvalidateTheProof() {
        assertTrue(proven(fixture(Stmt.Store(20, address(10), Expr.Const(1, 1), 1))).isEmpty())
        val indexed = Expr.Binary(BinOp.ADD, address(), Expr.Entry(Loc.Reg("rdx"), 8), 8)
        assertTrue(proven(fixture(Stmt.Store(20, indexed, Expr.Const(0, 4), 4))).isEmpty())
        assertEquals(setOf(load), proven(fixture(Stmt.Store(20, address(4), Expr.Const(7, 4), 4))))
    }

    @Test fun escapedAndExternallySuppliedObjectsAreNotFolded() {
        val call = CallSite(20, null, null)
        assertTrue(proven(fixture(Stmt.Call(20, call))) { if (it === call) listOf(pointer) else emptyList() }.isEmpty())
        assertTrue(proven(fixture(Stmt.Return(20, mapOf(Loc.Reg("rax") to pointer)))).isEmpty())
        assertTrue(proven(fixture(Stmt.Store(20, Expr.Entry(Loc.Reg("rdx"), 8), encode(pointer), 4))).isEmpty())
        assertTrue(LocalZeroFields.loads(fixture(), emptySet()) { emptyList() }.isEmpty())
    }

    @Test fun invalidatedDependencyIsRemovedTransitively() {
        val other = Expr.Load(address(4), 4)
        val f = fixture(Stmt.Store(20, address(), other, 4), Stmt.Store(21, address(4), Expr.Const(1, 4), 4))
        assertTrue(proven(f).isEmpty())
    }

    @Test fun nullableReceiverCannotLoseItsNullDereference() {
        val phi = SsaValue(1, Loc.Reg("rdi"), 8, 0, 0).also { it.phiInputs = linkedMapOf(1L to pointer, 2L to heap) }
        val f = fixture()
        f.values.single().def = Expr.Load(Expr.Binary(BinOp.ADD, Expr.Use(phi), Expr.Const(8, 8), 8), 4)
        assertTrue(proven(f).isEmpty())
    }

    @Test fun conditionalPropagationExcludesAnUnenteredTraversalBackedge() {
        val blocks = (0L..3L).associateWith { SsaBlock(it, emptyList()) }
        blocks.getValue(0).succ.add(1)
        blocks.getValue(1).pred.addAll(listOf(0, 2)); blocks.getValue(1).succ.addAll(listOf(2, 3))
        blocks.getValue(2).pred.add(1); blocks.getValue(2).succ.add(1)
        blocks.getValue(3).pred.add(1)
        val start = SsaValue(1, Loc.Reg("rdi"), 8, 0, 0).also { it.def = decode(load) }
        val next = SsaValue(2, Loc.Reg("rdi"), 8, 1, 1)
        next.phiInputs = linkedMapOf(0L to Expr.Use(start), 2L to Expr.Unknown("backedge", 8))
        blocks.getValue(0).stmts.add(Stmt.Assign(start)); blocks.getValue(1).phis.add(next)
        blocks.getValue(1).stmts.add(Stmt.Branch(1, Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Use(next), heap, 8)), 3, 2))
        val f = SsaFunction(0, blocks, listOf(start, next), emptyList())
        assertEquals(mapOf(1L to 3L), LocalConstants.fold(f, setOf(load)))
        assertEquals(heap, start.def)
    }

    @Test fun anExecutedBackedgeWidensTheInitialConstant() {
        val blocks = (0L..3L).associateWith { SsaBlock(it, emptyList()) }
        blocks.getValue(0).succ.add(1)
        blocks.getValue(1).pred.addAll(listOf(0, 2)); blocks.getValue(1).succ.addAll(listOf(2, 3))
        blocks.getValue(2).pred.add(1); blocks.getValue(2).succ.add(1)
        blocks.getValue(3).pred.add(1)
        val counter = SsaValue(1, Loc.Reg("rdi"), 4, 1, 1)
        val increment = SsaValue(2, Loc.Reg("rdi"), 4, 2, 2).also {
            it.def = Expr.Binary(BinOp.ADD, Expr.Use(counter), Expr.Const(1, 4), 4)
        }
        counter.phiInputs = linkedMapOf(0L to Expr.Const(0, 4), 2L to Expr.Use(increment))
        blocks.getValue(1).phis.add(counter); blocks.getValue(2).stmts.add(Stmt.Assign(increment))
        blocks.getValue(1).stmts.add(Stmt.Branch(1, Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Use(counter), Expr.Const(2, 4), 4)), 3, 2))
        val f = SsaFunction(0, blocks, listOf(counter, increment), emptyList())
        assertTrue(LocalConstants.fold(f, setOf(load)).isEmpty())
        assertIs<Expr.Binary>(increment.def)
    }

    @Test fun aKnownConditionSelectsAnUnknownValueWithoutInventingAnIntegerCondition() {
        val f = fixture()
        val input = Expr.Entry(Loc.Reg("rdi"), 8)
        f.values.single().def = Expr.Select(Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, load, Expr.Const(0, 4), 4)), input, heap, 8)
        LocalConstants.fold(f, setOf(load))
        assertEquals(input, f.values.single().def)
    }

    @Test fun aKnownConditionBecomesAWidthCorrectBooleanValue() {
        val f = fixture()
        f.values.single().def = Expr.BoolToInt(Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, load, Expr.Const(0, 4), 4)), 4)
        LocalConstants.fold(f, setOf(load))
        assertEquals(Expr.Const(1, 4), f.values.single().def)
    }
}
