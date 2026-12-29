package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstantReturnsTest {
    private fun call(target: Long) = Expr.CallResult(CallSite(100, target, null), Loc.Reg("rax"), 8)

    @Test fun recursiveForwardingUsesAllTerminalConstants() {
        val graph = mapOf(1L to listOf(Expr.Const(7, 8), call(2)), 2L to listOf(Expr.Const(0, 8), call(1)))
        assertEquals("int", ConstantReturns.type(1, graph::get))
        val wide = graph + (2L to listOf(Expr.Const(0x100000000L, 8), call(1)))
        assertEquals("long", ConstantReturns.type(1, wide::get))
    }

    @Test fun cyclesNullOnlyAndUnknownBranchesDoNotProveAnInteger() {
        assertNull(ConstantReturns.type(1) { listOf(call(1)) })
        assertNull(ConstantReturns.type(1) { listOf(Expr.Const(0, 8), call(1)) })
        val unknown = mapOf(1L to listOf(Expr.Const(1, 8), call(2)))
        assertNull(ConstantReturns.type(1, unknown::get))
        assertNull(ConstantReturns.type(1) { listOf(Expr.Const(1, 8), Expr.Entry(Loc.Reg("rdi"), 8)) })
    }
}
