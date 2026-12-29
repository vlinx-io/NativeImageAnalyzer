package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class InitializationWindowTest {
    private fun store(address: Long) = Stmt.Store(address, Expr.Entry(Loc.Reg("rdi"), 8), Expr.Const(1, 4), 4)
    private fun block(id: Long, vararg statements: Stmt) = SsaBlock(id, emptyList()).also { it.stmts.addAll(statements) }
    private fun prior(blocks: List<SsaBlock>, target: Stmt, allocation: CallSite) =
        blocks.associateBy { it.start }.let { map ->
            InitializationWindow.prior(map, map.keys, target, allocation) { map.getValue(it).succ.toList() }
        }?.map { it.statement }

    @Test fun earlierWritesAndCallsRemainVisibleUntilAllocation() {
        val allocation = CallSite(10, null, null)
        val before = store(9)
        val write = store(11)
        val call = Stmt.Call(12, CallSite(12, null, null))
        val zero = store(13)
        val b = block(0, before, Stmt.Call(10, allocation), write, call, zero)
        assertEquals(setOf(write, call), prior(listOf(b), zero, allocation)?.toSet())
    }

    @Test fun loopBackedgeCanMakeALaterWritePrecedeTheNextReset() {
        val allocation = CallSite(10, null, null)
        val entry = block(0, Stmt.Call(10, allocation)).also { it.succ.add(20) }
        val zero = store(21)
        val write = store(22)
        val loop = block(20, zero, write).also { it.succ.add(20) }
        assertEquals(listOf(write), prior(listOf(entry, loop), zero, allocation))
    }

    @Test fun reallocationStopsEffectsFromThePreviousLoopIteration() {
        val allocation = CallSite(10, null, null)
        val zero = store(11)
        val write = store(12)
        val loop = block(0, Stmt.Call(10, allocation), zero, write).also { it.succ.add(0) }
        assertEquals(emptyList(), prior(listOf(loop), zero, allocation))
    }

    @Test fun everyIncomingPathMustHaveTheAllocation() {
        val allocation = CallSite(10, null, null)
        val a = block(0, Stmt.Call(10, allocation)).also { it.succ.add(20) }
        val b = block(1).also { it.succ.add(20) }
        val zero = store(21)
        val join = block(20, zero)
        assertNull(prior(listOf(a, b, join), zero, allocation))
    }
}
