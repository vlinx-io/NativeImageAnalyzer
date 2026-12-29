package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame
import org.junit.jupiter.api.Test
import kotlin.test.*

class InlineReceiversTest {
    private fun frame(owner: String, method: String, bci: Int) =
        ResolvedInlineFrame(owner, method, -1, if (bci < 0) -1 else (bci.toLong() + 4) shl 2)
    private val caller = listOf(frame("Wrapper", "read", 4), frame("Main", "main", 80))
    private fun instance(owner: String, method: String) = CoreSignature(owner, method, emptyList(), "int", false, true)

    @Test fun exactInvocationFindsTheImmediateInlineReceiver() {
        val deep = listOf(frame("Nested", "work", 8), frame("Delegate", "get", 3)) + caller
        assertEquals("Delegate", InlineReceivers.owner(caller, listOf(deep), ::instance))
    }

    @Test fun DifferentBytecodeSitesMustNotShareReceiverTypes() {
        val other = listOf(frame("Wrapper", "read", 12), caller.last())
        assertEquals(caller, other) // Frame equality by design does not include BCI.
        assertFalse(InlineReceivers.sameInvocation(caller, other))
        assertNull(InlineReceivers.owner(caller, listOf(listOf(frame("Wrong", "get", 0)) + other), ::instance))
        assertFalse(InlineReceivers.sameInvocation(caller, listOf(caller.first(), frame("Main", "main", 81))))
    }

    @Test fun unknownOrAmbiguousAndStaticContextsSupplyNoReceiverProof() {
        val a = listOf(frame("A", "get", 0)) + caller
        val b = listOf(frame("B", "get", 0)) + caller
        assertNull(InlineReceivers.owner(caller, listOf(a, b), ::instance))
        assertNull(InlineReceivers.owner(listOf(frame("Wrapper", "read", -1)), listOf(a), ::instance))
        assertNull(InlineReceivers.owner(caller, listOf(a)) { o, m -> instance(o, m).copy(isStatic = true) })
        assertNull(InlineReceivers.owner(caller, listOf(a)) { o, m -> instance(o, m).copy(params = listOf("Object")) })
    }

    @Test fun onlyTheNullEdgeOfACompleteWordComparisonProvesTheValue() {
        val value = Expr.Load(Expr.Entry(Loc.Reg("rdi"), 8), 4)
        fun branch(kind: FlagKind, b: Expr, width: Int = 4, cc: Cc = Cc.E) =
            Stmt.Branch(10, Expr.Cond(cc, Expr.Flags(kind, value, b, width)), 20, 30)
        assertEquals(value, InlineReceivers.nullValue(branch(FlagKind.TEST, value), 20))
        assertEquals(value, InlineReceivers.nullValue(branch(FlagKind.CMP, Expr.Const(0, 4)), 20))
        assertEquals(value, InlineReceivers.nullValue(branch(FlagKind.CMP, Expr.Const(0, 4), cc = Cc.NE), 30))
        assertNull(InlineReceivers.nullValue(branch(FlagKind.TEST, value), 30))
        assertNull(InlineReceivers.nullValue(branch(FlagKind.TEST, value, 1), 20))
        assertNull(InlineReceivers.nullValue(branch(FlagKind.CMP, Expr.Const(1, 4)), 20))
        assertNull(InlineReceivers.nullValue(branch(FlagKind.TEST, Expr.Const(1, 4)), 20))
    }
}
