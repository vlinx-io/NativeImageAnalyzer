package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReferenceOriginsTest {
    private val a = CallSite(1, 100, null)
    private val b = CallSite(2, 200, null)
    private fun types(e: Expr) = ReferenceOrigins.exactTypes(e) {
        when ((it as? Expr.Caught)?.call) { a -> "A"; b -> "B"; else -> null }
    }
    private fun phi(vararg values: Expr) = SsaValue(1, Loc.Reg("rax"), 8, 10, 10).apply {
        phiInputs = values.withIndex().associateTo(linkedMapOf()) { it.index.toLong() to it.value }
    }

    @Test fun constructorResultsAreExactButDeclaredReturnTypesAreNot() {
        val sig = CoreSignature("A", "<init>", emptyList(), "A", true, true)
        val factory = CorePipeline.ResolvedCall(sig, emptyList(), a, null)
        val result = Expr.CallResult(a, Loc.Reg("rax"), 8)
        assertEquals("A", ReferenceOrigins.allocationType(result) { factory })
        assertEquals("A", ReferenceOrigins.allocationType(result) { factory.copy(delegation = "alloc-merged") })
        assertNull(ReferenceOrigins.allocationType(result) { factory.copy(sig = sig.copy(name = "get")) })
        assertNull(ReferenceOrigins.allocationType(result.copy(loc = Loc.Reg("xmm0"))) { factory })
        assertNull(ReferenceOrigins.allocationType(Expr.Caught(a)) { factory })
        assertEquals("A", ReferenceOrigins.allocationType(Expr.Caught(a)) { factory.copy(delegation = "throw") })
    }

    @Test fun sharedCopiesPreserveAllExactFactoryOrigins() {
        val p = phi(Expr.Caught(a), Expr.Caught(b))
        val copy = SsaValue(2, Loc.Slot(8), 8, 20, 20).apply { def = Expr.Use(p) }
        assertEquals(setOf("A", "B"), types(Expr.Use(phi(Expr.Use(p), Expr.Use(copy)))))
    }

    @Test fun ordinaryCallExceptionAndParameterRemainUnknown() {
        assertNull(types(Expr.Use(phi(Expr.Caught(a), Expr.Caught(CallSite(3, 300, null))))))
        assertNull(types(Expr.Use(phi(Expr.Caught(a), Expr.Entry(Loc.Reg("rdi"), 8)))))
    }

    @Test fun cyclesRequireAnIndependentAllocationAnchor() {
        val p = phi()
        p.phiInputs!![0] = Expr.Use(p)
        assertNull(types(Expr.Use(p)))
        p.phiInputs!![1] = Expr.Caught(a)
        assertEquals(setOf("A"), types(Expr.Use(p)))
        p.phiInputs!![2] = Expr.Entry(Loc.Reg("rsi"), 8)
        assertNull(types(Expr.Use(p)))
    }

    @Test fun bothSelectedOriginsMustBeKnown() {
        val condition = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Const(0, 4), Expr.Const(1, 4), 4))
        assertEquals(setOf("A", "B"), types(Expr.Select(condition, Expr.Caught(a), Expr.Caught(b), 8)))
        assertNull(types(Expr.Select(condition, Expr.Caught(a), Expr.Const(0, 8), 8)))
    }

    @Test fun narrowingAndArithmeticDoNotPreserveExactObjectIdentity() {
        assertNull(types(Expr.Trunc(Expr.Caught(a), 4)))
        assertNull(types(Expr.Binary(BinOp.ADD, Expr.Caught(a), Expr.Const(8, 8), 8)))
    }

    @Test fun savedStringCopiesKeepTheIdentityOfTheLoopValue() {
        val loop = phi(Expr.CallResult(a, Loc.Reg("rax"), 8), Expr.CallResult(b, Loc.Reg("rax"), 8))
        val saved = SsaValue(2, Loc.Slot(16), 8, 20, 20).apply { def = Expr.Use(loop) }
        val reload = SsaValue(3, Loc.Reg("rax"), 8, 30, 30).apply { def = Expr.Use(saved) }
        assertTrue(ReferenceOrigins.sameCopiedValue(Expr.Use(loop), Expr.Use(reload)))
    }

    @Test fun separateFieldReadsDoNotAcquireCopyIdentity() {
        val address = Expr.Entry(Loc.Reg("rdi"), 8)
        val first = SsaValue(1, Loc.Reg("rax"), 8, 10, 10).apply { def = Expr.Load(address, 8) }
        val later = SsaValue(2, Loc.Reg("rax"), 8, 20, 20).apply { def = Expr.Load(address, 8) }
        assertFalse(ReferenceOrigins.sameCopiedValue(Expr.Use(first), Expr.Use(later)))
        assertFalse(ReferenceOrigins.sameCopiedValue(first.def!!, later.def!!))
        val saved = SsaValue(3, Loc.Slot(16), 8, 30, 30).apply { def = Expr.Use(first) }
        assertTrue(ReferenceOrigins.sameCopiedValue(Expr.Use(first), Expr.Use(saved)))
    }

    @Test fun invalidCopyCyclesDoNotProveReferenceIdentity() {
        val first = phi()
        val second = SsaValue(2, Loc.Reg("rax"), 8, 20, 20).apply { def = Expr.Use(first) }
        first.def = Expr.Use(second)
        assertFalse(ReferenceOrigins.sameCopiedValue(Expr.Use(first), Expr.Use(second)))
    }
}
