package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstructorAllocationsTest {
    private val rax = Loc.Reg("rax")
    private fun result(site: CallSite) = Expr.CallResult(site, rax, 8)
    private fun exit(e: Expr) = Stmt.Return(99, mapOf(rax to e))
    private fun block(id: Long, vararg statements: Stmt) = SsaBlock(id, emptyList()).also { it.stmts.addAll(statements) }
    private fun valid(blocks: List<SsaBlock>, vararg sites: CallSite): Boolean {
        val map = blocks.associateBy { it.start }
        return ConstructorAllocations.valid(map, blocks.first().start, map.keys, sites.toSet()) { map.getValue(it).succ.toList() }
    }

    @Test fun oneAllocationCanBeReturnedThroughACopy() {
        val a = CallSite(10, null, null)
        val v = SsaValue(1, rax, 8, 0, 11).also { it.def = result(a) }
        assertTrue(valid(listOf(block(0, Stmt.Call(10, a), exit(Expr.Use(v)))), a))
    }

    @Test fun exclusiveSitesCanMergeAtAReturnPhi() {
        val a = CallSite(10, null, null); val b = CallSite(20, null, null)
        val entry = block(0).also { it.succ.addAll(listOf(10, 20)) }
        val left = block(10, Stmt.Call(10, a)).also { it.succ.add(30) }
        val right = block(20, Stmt.Call(20, b)).also { it.succ.add(30) }
        val phi = SsaValue(1, rax, 8, 30, 30).also { it.phiInputs = linkedMapOf(10L to result(a), 20L to result(b)) }
        assertTrue(valid(listOf(entry, left, right, block(30, exit(Expr.Use(phi)))), a, b))
    }

    @Test fun twoAllocationsOnOnePathAreRejected() {
        val a = CallSite(10, null, null); val b = CallSite(20, null, null)
        assertFalse(valid(listOf(block(0, Stmt.Call(10, a), Stmt.Call(20, b), exit(result(b)))), a, b))
    }

    @Test fun allocationInALoopIsNotOneAllocationPerPath() {
        val a = CallSite(10, null, null)
        val loop = block(0, Stmt.Call(10, a)).also { it.succ.addAll(listOf(0, 20)) }
        assertFalse(valid(listOf(loop, block(20, exit(result(a)))), a))
    }

    @Test fun returningAnExistingObjectDoesNotProveConstructorOwnership() {
        val a = CallSite(10, null, null)
        assertFalse(valid(listOf(block(0, Stmt.Call(10, a), exit(Expr.Entry(Loc.Reg("rdi"), 8)))), a))
    }

    @Test fun aReturnPathWithoutAllocationIsRejected() {
        val a = CallSite(10, null, null)
        val entry = block(0).also { it.succ.addAll(listOf(10, 20)) }
        val left = block(10, Stmt.Call(10, a)).also { it.succ.add(20) }
        assertFalse(valid(listOf(entry, left, block(20, exit(result(a)))), a))
    }
}
