package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class FreshArrayWritesTest {
    @Test fun onlyCurrentPathAllocationWritesArePrivate() {
        val fresh = CallSite(10, 100, null)
        val previous = CallSite(20, 100, null)
        fun address(call: CallSite, offset: Long = 8, loc: Loc = Loc.Reg("rax")) =
            Expr.Binary(BinOp.ADD, Expr.CallResult(call, loc, 8), Expr.Const(offset, 8), 8)
        val allowed = mapOf(fresh to 52L)
        assertTrue(FreshArrayWrites.contains(address(fresh), 4, allowed) { it })
        assertTrue(FreshArrayWrites.contains(address(fresh, 44), 8, allowed) { it })
        assertFalse(FreshArrayWrites.contains(address(fresh, 44), 16, allowed) { it })
        assertFalse(FreshArrayWrites.contains(address(fresh, Long.MAX_VALUE), 8, allowed) { it })
        assertFalse(FreshArrayWrites.contains(address(previous), 4, allowed) { it })
        assertFalse(FreshArrayWrites.contains(address(fresh, -8), 4, allowed) { it })
        assertFalse(FreshArrayWrites.contains(address(fresh, loc = Loc.Reg("rdx")), 4, allowed) { it })
        val external = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("rdi"), 8), Expr.Const(8, 8), 8)
        assertFalse(FreshArrayWrites.contains(external, 4, allowed) { it })
        val indirect = Expr.Binary(BinOp.ADD, Expr.Load(address(fresh), 8), Expr.Const(8, 8), 8)
        assertFalse(FreshArrayWrites.contains(indirect, 4, allowed) { it })
        val truncated = Expr.Binary(BinOp.ADD, Expr.Ext(Expr.Trunc(Expr.CallResult(fresh, Loc.Reg("rax"), 8), 4), false, 8), Expr.Const(8, 8), 8)
        assertFalse(FreshArrayWrites.contains(truncated, 4, allowed) { it })
    }
}
