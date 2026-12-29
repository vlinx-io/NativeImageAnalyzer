package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformReferenceDelegation
import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformReferenceDelegationTest {
    private fun frame(owner: String, method: String, bci: Int) = ResolvedInlineFrame(owner, method, 1, (bci + 4L) shl 2)

    @Test fun delegateSubtreeUsesEveryInvocationBci() {
        val frames = listOf(frame("platform.Api", "adapter", 3), frame("platform.Api", "entry", 4), frame("app.Owner", "run", 10))
        assertTrue(InlinedReferenceDelegation.sameDelegationInvocation(frames, frames))
        assertTrue(InlinedReferenceDelegation.sameDelegationInvocation(listOf(frame("platform.Leaf", "body", 9)) + frames, frames))
        assertFalse(InlinedReferenceDelegation.sameDelegationInvocation(frames.drop(1), frames))
    }

    @Test fun allocationAtAdapterReturnIsNotAnotherDelegateCall() {
        val frames = listOf(frame("platform.Api", "adapter", 3), frame("platform.Api", "entry", 4), frame("app.Owner", "run", 10))
        val continuation = listOf(frame("platform.Api", "adapter", 6)) + frames.drop(1)
        // The frame type's ordinary equality deliberately ignores BCI.
        assertEquals(frames.first(), continuation.first())
        assertFalse(InlinedReferenceDelegation.sameDelegationInvocation(continuation, frames))
    }

    @Test fun separateCallerInvocationsRemainDistinct() {
        val frames = listOf(frame("platform.Api", "adapter", 3), frame("app.Owner", "run", 10))
        assertFalse(InlinedReferenceDelegation.sameDelegationInvocation(frames.dropLast(1) + frame("app.Owner", "run", 20), frames))
        assertFalse(InlinedReferenceDelegation.sameDelegationInvocation(emptyList(), frames))
    }

    private val text = "Ljava/lang/String;"
    private val type = "Ljava/lang/Class;"
    private val logger = "Ljava/util/logging/Logger;"
    private val leaf = PlatformBytecode.Member("java.util.logging.Logger", "demandLogger", "($text$text$type)$logger")
    private fun methods() = PlatformBytecode.methods(leaf.owner)
    private fun root() = methods().single { it.name == "getLogger" && it.descriptor == "($text)$logger" }
    private fun proof() = assertNotNull(PlatformReferenceDelegation.prove(leaf.owner, root(), leaf, methods()))

    @Test fun actualPlatformWrapperRetainsNullAndCallerObligations() {
        val p = proof()
        assertEquals(listOf(PlatformReferenceDelegation.Value.Argument(0),
            PlatformReferenceDelegation.Value.Null, PlatformReferenceDelegation.Value.Caller), p.arguments)
        assertEquals(2, p.steps.size)
        assertEquals(listOf("getLogger", "getLogger"), p.steps.map { it.method.name })
    }

    @Test fun resourceBundleOverloadWithAdditionalSetupIsRejected() {
        val root = methods().single { it.name == "getLogger" && it.descriptor == "($text$text)$logger" }
        assertNull(PlatformReferenceDelegation.prove(leaf.owner, root, leaf, methods()))
    }

    @Test fun handlersAndSynchronizationAreNotTransparent() {
        val r = root()
        assertNull(PlatformReferenceDelegation.prove(leaf.owner, r.copy().apply { hasExceptionHandlers = true }, leaf, methods()))
        assertNull(PlatformReferenceDelegation.prove(leaf.owner, r.copy(access = r.access or 0x20), leaf, methods()))
    }

    @Test fun bytecodeArgumentsAreMappedByPositionRatherThanPrefix() {
        val leaf = PlatformBytecode.Member("platform.Example", "terminal", "($text$text)$text")
        fun load(offset: Int, slot: Int) = PlatformBytecode.Instruction(offset, 25).apply { local = slot }
        val root = PlatformBytecode.Method("api", leaf.descriptor, 9, listOf(load(0, 1), load(2, 0),
            PlatformBytecode.Instruction(4, 184, leaf), PlatformBytecode.Instruction(7, 176)))
        val p = assertNotNull(PlatformReferenceDelegation.prove(leaf.owner, root, leaf, listOf(root)))
        assertEquals(listOf(PlatformReferenceDelegation.Value.Argument(1), PlatformReferenceDelegation.Value.Argument(0)), p.arguments)
        val a = Expr.Entry(Loc.Reg("rdi"), 8); val b = Expr.Entry(Loc.Reg("rsi"), 8)
        assertEquals(listOf(b, a), InlinedReferenceDelegation.recover(p, 2, listOf(a, b), "app.Owner") { null })
    }

    @Test fun callerIdentityMustMatchAndCannotBeUnknown() {
        val arg = Expr.Entry(Loc.Reg("rdi"), 8)
        val args = listOf(arg, Expr.Const(0, 8), Expr.Const(42, 8))
        assertEquals(listOf(arg), InlinedReferenceDelegation.recover(proof(), 1, args, "app.Owner") { "app.Owner" })
        assertNull(InlinedReferenceDelegation.recover(proof(), 1, args, "app.Other") { "app.Owner" })
        assertNull(InlinedReferenceDelegation.recover(proof(), 1, args, "app.Owner") { null })
    }

    @Test fun nonNullBundleCannotBeSilentlyDiscarded() {
        val args = listOf(Expr.Entry(Loc.Reg("rdi"), 8), Expr.Const(7, 8), Expr.Const(42, 8))
        assertNull(InlinedReferenceDelegation.recover(proof(), 1, args, "app.Owner") { "app.Owner" })
    }

    @Test fun nativeHeapBaseNullIsDistinctFromAdjacentImageReferences() {
        val input = Expr.Entry(Loc.Reg("rdi"), 8)
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val copy = SsaValue(1, Loc.Reg("rsi"), 8, 0, 0).apply { def = heap }
        val args = listOf(input, Expr.Use(copy), Expr.Const(42, 8))
        assertEquals(listOf(input), InlinedReferenceDelegation.recover(proof(), 1, args, "app.Owner") { "app.Owner" })
        val nonNull = args.toMutableList().apply { this[1] = Expr.Binary(BinOp.ADD, heap, Expr.Const(8, 8), 8) }
        assertNull(InlinedReferenceDelegation.recover(proof(), 1, nonNull, "app.Owner") { "app.Owner" })
    }

    @Test fun arbitraryCallsOrFieldStoresCannotBeErased() {
        val r = root()
        for (extra in listOf(PlatformBytecode.Instruction(-1, 181),
            PlatformBytecode.Instruction(-1, 184, PlatformBytecode.Member("other.API", "effect", "()$text")))) {
            assertNull(PlatformReferenceDelegation.prove(leaf.owner,
                r.copy(instructions = listOf(extra) + r.instructions), leaf, methods()))
        }
    }

    @Test fun discardedOrPrimitivePublicArgumentsAreNotGuessed() {
        assertNull(PlatformReferenceDelegation.parameters("(I)$text"))
        assertNull(PlatformReferenceDelegation.parameters("(J)$text"))
        assertEquals(listOf("[I", "[[Ljava/lang/Object;"), PlatformReferenceDelegation.parameters("([I[[Ljava/lang/Object;)$text"))
    }
}
