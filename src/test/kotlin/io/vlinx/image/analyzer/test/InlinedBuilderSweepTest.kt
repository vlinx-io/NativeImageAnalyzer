package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class InlinedBuilderSweepTest {
    private data class SweepCase(
        val allocCall: CallSite,
        val helperCall: CallSite,
        val voidInitCall: CallSite,
        val stores: List<Stmt.Store>,
        val liveBlocks: List<SsaBlock>,
        val candidateAllocs: List<Triple<InlinedDependencyOps.AllocIdentity, Set<SsaValue>, CallSite?>>,
        val candidateCalls: LinkedHashSet<CallSite>,
        val roots: ExpressionRoots
    )

    private fun buildCase(escapeHelper: Boolean = false, escapeAlloc: Boolean = false): SweepCase {
        val r14 = Expr.Entry(Loc.Reg("r14"), 8)
        val rdi = Expr.Entry(Loc.Reg("rdi"), 8)
        val allocCall = CallSite(0x100L, 0x900L, null)
        val helperCall = CallSite(0x50L, 0x800L, null)
        val voidInitCall = CallSite(0x40L, 0x700L, null)

        val vAlloc = SsaValue(1, Loc.Reg("rax"), 8, 0x10L, 0x100L).apply {
            def = Expr.CallResult(allocCall, Loc.Reg("rax"), 8)
        }
        val vCopy = SsaValue(2, Loc.Reg("rcx"), 8, 0x10L, 0x106L).apply {
            def = Expr.Use(vAlloc)
        }
        val vPhi = SsaValue(3, Loc.Reg("rcx"), 8, 0x20L, 0x110L).apply {
            phiInputs = linkedMapOf(0x10L to Expr.Use(vCopy))
        }
        val vHelper = SsaValue(4, Loc.Reg("rax"), 8, 0x00L, 0x50L).apply {
            def = Expr.CallResult(helperCall, Loc.Reg("rax"), 8)
        }
        val vComp = SsaValue(
            5, Loc.Reg("rdx"), 8, 0x00L, 0x58L
        ).apply {
            def = Expr.Binary(BinOp.SHR, Expr.Binary(BinOp.SUB, Expr.Use(vHelper), r14, 8), Expr.Const(3L, 8), 8)
        }

        val st4 = Stmt.Store(0x110L, Expr.Binary(BinOp.ADD, Expr.Use(vPhi), Expr.Const(4L, 8), 8), Expr.Const(1091811L, 4), 4)
        val st8 = Stmt.Store(0x120L, Expr.Binary(BinOp.ADD, Expr.Use(vPhi), Expr.Const(8L, 8), 8), Expr.Trunc(Expr.Use(vComp), 4), 4)
        val st12 = Stmt.Store(0x124L, Expr.Binary(BinOp.ADD, Expr.Use(vPhi), Expr.Const(12L, 8), 8), Expr.Const(0L, 4), 4)
        val stores = arrayListOf(st4, st8, st12)

        val b0 = SsaBlock(0x00L, listOf(0x40L, 0x50L, 0x58L)).apply {
            stmts.add(Stmt.Call(0x40L, voidInitCall))
            stmts.add(Stmt.Call(0x50L, helperCall))
            stmts.add(Stmt.Assign(vHelper))
            stmts.add(Stmt.Assign(vComp))
        }
        val b1 = SsaBlock(0x10L, listOf(0x100L, 0x106L)).apply {
            stmts.add(Stmt.Call(0x100L, allocCall))
            stmts.add(Stmt.Assign(vAlloc))
            stmts.add(Stmt.Assign(vCopy))
        }
        val b2 = SsaBlock(0x20L, listOf(0x110L, 0x120L, 0x124L, 0x130L)).apply {
            phis.add(vPhi)
            stmts.add(st4)
            stmts.add(st8)
            stmts.add(st12)
            if (escapeHelper) {
                val esc = Stmt.Store(0x128L, Expr.Binary(BinOp.ADD, rdi, Expr.Const(24L, 8), 8), Expr.Trunc(Expr.Use(vComp), 4), 4)
                stmts.add(esc)
                stores.add(esc)
            }
            if (escapeAlloc) {
                val esc = Stmt.Store(0x12cL, Expr.Binary(BinOp.ADD, rdi, Expr.Const(32L, 8), 8), Expr.Trunc(Expr.Use(vPhi), 4), 4)
                stmts.add(esc)
                stores.add(esc)
            }
            stmts.add(Stmt.Return(0x130L, emptyMap()))
        }

        val roots = ExpressionRoots()
        val allocKey = InlinedDependencyOps.AllocIdentity.SlowCall(allocCall)
        val allocVals = setOf(vAlloc, vCopy, vPhi)
        val candidateAllocs = arrayListOf(Triple<InlinedDependencyOps.AllocIdentity, Set<SsaValue>, CallSite?>(allocKey, allocVals, allocCall))
        val candidateCalls = linkedSetOf(voidInitCall, helperCall)
        return SweepCase(allocCall, helperCall, voidInitCall, stores, listOf(b0, b1, b2), candidateAllocs, candidateCalls, roots)
    }

    @Test
    fun sweepsAllFieldStoresOfDeadHelperAllocationAndDropsItsProducerCall() {
        val tc = buildCase()
        val consumedStores = HashSet<Stmt.Store>()
        val removedCalls = HashSet<CallSite>()
        InlinedDependencyOps.sweepDeadCandidates(tc.candidateAllocs, tc.candidateCalls, tc.liveBlocks, tc.roots, consumedStores, removedCalls)

        // All three stores (+4, +8, +12) must be consumed (previously .any{} short-circuited on +4)
        assertEquals(tc.stores.toSet(), consumedStores)
        assertTrue(tc.allocCall in removedCalls)
        assertTrue(tc.helperCall in removedCalls)
        assertTrue(tc.voidInitCall in removedCalls)
    }

    @Test
    fun keepsProducerCallWhenResultEscapesBeyondDeadStores() {
        val tc = buildCase(escapeHelper = true)
        val consumedStores = HashSet<Stmt.Store>()
        val removedCalls = HashSet<CallSite>()
        InlinedDependencyOps.sweepDeadCandidates(tc.candidateAllocs, tc.candidateCalls, tc.liveBlocks, tc.roots, consumedStores, removedCalls)

        assertEquals(tc.stores.take(3).toSet(), consumedStores)
        assertTrue(tc.allocCall in removedCalls)
        assertFalse(tc.helperCall in removedCalls)
        assertTrue(tc.voidInitCall in removedCalls)
    }

    @Test
    fun preservesAllocationStoresAndProducerWhenAllocationEscapes() {
        val tc = buildCase(escapeAlloc = true)
        val consumedStores = HashSet<Stmt.Store>()
        val removedCalls = HashSet<CallSite>()
        InlinedDependencyOps.sweepDeadCandidates(tc.candidateAllocs, tc.candidateCalls, tc.liveBlocks, tc.roots, consumedStores, removedCalls)

        assertTrue(consumedStores.isEmpty())
        assertFalse(tc.allocCall in removedCalls)
        assertFalse(tc.helperCall in removedCalls)
        assertTrue(tc.voidInitCall in removedCalls)
    }
}
