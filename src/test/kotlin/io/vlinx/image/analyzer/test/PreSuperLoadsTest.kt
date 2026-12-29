package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class PreSuperLoadsTest {
    private val allocation = CallSite(10, 100, null)
    private val receiver = Expr.CallResult(allocation, Loc.Reg("rax"), 8)
    private val superCall = Stmt.Call(40, CallSite(40, 200, null))

    private fun zeroStore(addr: Long, off: Long): Stmt.Store =
        Stmt.Store(addr, Expr.Binary(BinOp.ADD, receiver, Expr.Const(off, 8), 8), Expr.Const(0, 4), 4)

    private fun isZero(st: Stmt.Store): Boolean =
        ((st.target as? Expr.Binary)?.a == receiver) && (st.value as? Expr.Const)?.value == 0L

    private fun runZeros(vararg prefix: Stmt): List<Stmt.Store>? {
        val block = SsaBlock(0, emptyList()).also {
            it.stmts.addAll(listOf(Stmt.Call(10, allocation)) + prefix + superCall)
        }
        return ConstructorDelegation.zeros(
            SsaFunction(0, mapOf(0L to block), emptyList(), emptyList()),
            allocation,
            superCall,
            40,
            { (it as? Expr.Binary)?.a },
            { ((it as? Expr.Binary)?.b as? Expr.Const)?.value },
            { value, _ -> (value as? Expr.Const)?.value == 0L }
        )
    }

    @Test fun allowsDisjointPreAllocLoadsAfterAllocationZeroStores() {
        val z = zeroStore(15, 4)
        val loaded = SsaValue(1, Loc.Reg("rdx"), 8, 0, 20).also {
            it.def = Expr.Load(Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("rdi"), 8), Expr.Const(8, 8), 8), 4)
        }
        val assign = Stmt.Assign(loaded)
        val prior = listOf(
            InitializationWindow.Point(0, z),
            InitializationWindow.Point(0, assign)
        )
        assertTrue(PreSuperLoads.isHoistable(assign, prior, allocation, ::isZero))
        assertEquals(listOf(z), runZeros(z, assign))
    }

    @Test fun rejectsLoadsReadingFreshAllocationOrInterleavedWithNonZeroCall() {
        val z = zeroStore(15, 4)
        val selfRead = SsaValue(2, Loc.Reg("rax"), 8, 0, 20).also {
            it.def = Expr.Load(Expr.Binary(BinOp.ADD, receiver, Expr.Const(8, 8), 8), 4)
        }
        val selfAssign = Stmt.Assign(selfRead)
        assertFalse(
            PreSuperLoads.isHoistable(
                selfAssign,
                listOf(InitializationWindow.Point(0, z), InitializationWindow.Point(0, selfAssign)),
                allocation,
                ::isZero
            )
        )
        assertNull(runZeros(z, selfAssign))

        val priorCall = CallSite(18, 300, null)
        val callRead = SsaValue(3, Loc.Reg("rdx"), 8, 0, 25).also {
            it.def = Expr.Load(Expr.Binary(BinOp.ADD, Expr.CallResult(priorCall, Loc.Reg("rax"), 8), Expr.Const(8, 8), 8), 4)
        }
        val callAssign = Stmt.Assign(callRead)
        assertFalse(
            PreSuperLoads.isHoistable(
                callAssign,
                listOf(InitializationWindow.Point(0, Stmt.Call(18, priorCall)), InitializationWindow.Point(0, callAssign)),
                allocation,
                ::isZero
            )
        )
        assertFalse(
            PreSuperLoads.isHoistable(
                Stmt.Assign(SsaValue(4, Loc.Reg("rdx"), 4, 0, 30).also {
                    it.def = Expr.Binary(BinOp.SDIV, Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4), Expr.Const(2, 4), 4)
                }),
                emptyList(),
                allocation,
                ::isZero
            )
        )
    }
}
