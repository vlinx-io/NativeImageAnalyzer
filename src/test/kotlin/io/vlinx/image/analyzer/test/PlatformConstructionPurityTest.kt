package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode as B
import io.vlinx.image.analyzer.core.PlatformConstructionPurity
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformConstructionPurityTest {
    @Test fun actualSetAndListConstructorsBuildOnlyPrivateState() {
        for (owner in listOf("java.util.concurrent.CopyOnWriteArraySet", "java.util.concurrent.CopyOnWriteArrayList"))
            assertTrue(PlatformConstructionPurity.prove(owner, B::methods), owner)
    }
    private fun prove(extra: B.Instruction) = PlatformConstructionPurity.prove("Root") {
        listOf(B.Method("<init>", "()V", 1, listOf(extra, B.Instruction(2, 177))))
    }
    @Test fun externalStateObservationsAndPublicationAreRejected() {
        for (op in listOf(178, 179, 180, 184, 185, 186, 194, 195, 191))
            assertFalse(prove(B.Instruction(0, op, B.Member("Other", "state", "I"))), "opcode $op")
    }
    @Test fun branchesAndArgumentsCannotHideObservableBehavior() {
        for (op in listOf(43, 153, 167, 172, 176, 177, 197)) assertFalse(prove(B.Instruction(0, op)))
    }
    @Test fun nativeBodiesHandlersAndRecursionReject() {
        for (method in listOf(
            B.Method("<init>", "()V", 1 or 256, listOf(B.Instruction(0, 177))),
            B.Method("<init>", "()V", 1, listOf(B.Instruction(0, 177))).also { it.hasExceptionHandlers = true },
            B.Method("<init>", "()V", 1, listOf(B.Instruction(0, 183, B.Member("Root", "<init>", "()V")), B.Instruction(3, 177)))))
            assertFalse(PlatformConstructionPurity.prove("Root") { listOf(method) })
    }
    @Test fun finalSetterMustOnlyWriteItsOwnOneReferenceArgument() {
        val ctor = B.Method("<init>", "()V", 1, listOf(B.Instruction(0, 42), B.Instruction(1, 42),
            B.Instruction(2, 182, B.Member("Root", "set", "(Ljava/lang/Object;)V")), B.Instruction(5, 177)))
        val set = B.Method("set", "(Ljava/lang/Object;)V", 16, listOf(B.Instruction(0, 42), B.Instruction(1, 43),
            B.Instruction(2, 181, B.Member("Root", "value", "Ljava/lang/Object;")), B.Instruction(5, 177)))
        fun check(s: B.Method) = PlatformConstructionPurity.prove("Root") { listOf(ctor, s) }
        assertTrue(check(set))
        assertFalse(check(set.copy(access = 0)))
        assertFalse(check(set.copy(instructions = set.instructions + B.Instruction(6, 178))))
        assertFalse(check(set.copy(instructions = set.instructions.map { if (it.opcode == 181) it.copy(member = B.Member("Other", "value", "Ljava/lang/Object;")) else it })))
    }
}
