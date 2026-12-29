package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode as B
import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.core.PlatformConstructorDelegation as D
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformConstructorDelegationTest {
    private val terminal = Signatures.fromDescriptor("java.util.HashMap", "putMapEntries", "(Ljava/util/Map;Z)V", false, false)
    private fun methods(owner: String) = B.methods(owner)
    private fun constructor(owner: String, descriptor: String) = methods(owner).single { it.name == "<init>" && it.descriptor == descriptor }
    private fun proof(owner: String = "java.util.LinkedHashMap", edit: (B.Method) -> B.Method = { it }) = D.prove(owner,
        edit(constructor(owner, "(Ljava/util/Map;)V")), constructor(owner, "()V"), terminal) { it.owner in setOf(owner, terminal.owner) }

    @Test fun bothActualMapCopyConstructorsHaveTheExactDefaultPrefixAndHelper() {
        for (owner in listOf("java.util.LinkedHashMap", "java.util.HashMap")) {
            val p = assertNotNull(proof(owner))
            assertEquals("(Ljava/util/Map;)V", p.descriptor)
            assertEquals(listOf(D.Input.Argument(0), D.Input.Constant(0)), p.inputs)
            assertEquals(182, constructor(owner, p.descriptor).instructions.single { it.offset == p.callOffset }.opcode)
        }
    }
    @Test fun changedPrefixOrExtraEffectsCannotBeCollapsed() {
        assertNull(proof(edit = { m -> m.copy(instructions = m.instructions.toMutableList().also { it[0] = B.Instruction(0, 43) }) }))
        for (op in listOf(184, 181, 153)) assertNull(proof(edit = { m -> m.copy(instructions = m.instructions.toMutableList().also {
            it.add(it.lastIndex, B.Instruction(999, op))
        }) }))
    }
    @Test fun handlersVisibilityAndDifferentTerminalDeclarationsReject() {
        assertNull(proof(edit = { it.copy().also { m -> m.hasExceptionHandlers = true } }))
        assertNull(proof(edit = { it.copy(access = it.access and 1.inv()) }))
        val owner = "java.util.LinkedHashMap"
        val ctor = constructor(owner, "(Ljava/util/Map;)V"); val default = constructor(owner, "()V")
        assertNull(D.prove(owner, ctor, default, terminal) { false })
        assertNull(D.prove(owner, ctor, default, terminal.copy(name = "different")) { true })
        assertNull(D.prove(owner, ctor, default, terminal.copy(isStatic = true)) { true })
        assertNull(D.prove(owner, ctor, default, terminal.copy(returnType = "int")) { true })
    }
    private fun constant(e: Expr) = (ExpressionRoots().resolve(e) as? Expr.Const)?.value
    @Test fun theNativeBooleanAndEveryPublicArgumentMustAgree() {
        val p = assertNotNull(proof()); val input = Expr.Entry(Loc.Reg("rsi"), 8)
        assertEquals(listOf(input), D.recover(p, 1, listOf(input, Expr.Const(0, 4)), ::constant))
        assertNull(D.recover(p, 1, listOf(input, Expr.Const(1, 4)), ::constant))
        assertNull(D.recover(p, 1, listOf(input, Expr.Entry(Loc.Reg("rdx"), 4)), ::constant))
        assertNull(D.recover(p, 2, listOf(input, Expr.Const(0, 4)), ::constant))
        assertNull(D.recover(p, 1, listOf(input), ::constant))
    }
    @Test fun duplicateInputsRequireNativeIdentityAndUnusedInputsReject() {
        val p = D.Proof("(Ljava/lang/Object;)V", 0, listOf(D.Input.Argument(0), D.Input.Argument(0)))
        val input = Expr.Entry(Loc.Reg("rsi"), 8)
        assertEquals(listOf(input), D.recover(p, 1, listOf(input, input), ::constant))
        assertNull(D.recover(p, 1, listOf(input, Expr.Entry(Loc.Reg("rdx"), 8)), ::constant))
        assertNull(D.recover(p.copy(inputs = listOf(D.Input.Constant(0))), 1, listOf(Expr.Const(0, 4)), ::constant))
    }
    private fun function(vararg code: String): SsaFunction {
        val instructions = code.mapIndexed { index, line -> NativeValueFlow.Instruction(index.toLong(), 1,
            line.substringBefore(' '), line.substringAfter(' ', "")) }
        return SsaBuilder(NativeValueFlow.create(instructions)!!).build()
    }
    private val bits = 0.75f.toRawBits()
    private val recipe = PlatformDefaultInitialization.Recipe(56, mapOf(20 to ByteArray(4) { (bits ushr (8 * it)).toByte() }))
    private fun prefix(vararg body: String, changeHandlers: Boolean = false): List<Stmt.Store>? {
        val f = function("call 100", *body, "call 200", "ret")
        val calls = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
        val allocation = calls.first().site; val terminal = calls.last().site
        if (changeHandlers) terminal.handlers = setOf(999)
        return D.prefix(f, allocation, terminal, recipe, { e, width -> constant(e)?.let { bits ->
            ByteArray(width) { (bits ushr (8 * it)).toByte() }
        } })
    }
    @Test fun aPrivateInitializationCanJoinTheOneSurvivingConstructorHelper() {
        assertEquals(1, assertNotNull(prefix("mov dword ptr [rax + 20], $bits")).size)
        assertEquals(2, assertNotNull(prefix("mov dword ptr [rax + 4], 0", "mov dword ptr [rax + 20], $bits")).size)
    }
    @Test fun theWindowRejectsPublicationReadsOtherCallsAndChangedHandlers() {
        val store = "mov dword ptr [rax + 20], $bits"
        assertNull(prefix(store, "mov qword ptr [rsi], rax"))
        assertNull(prefix(store, "mov ecx, dword ptr [rax + 20]"))
        assertNull(prefix(store, "call 300"))
        assertNull(prefix(store, changeHandlers = true))
        assertNull(prefix(store, "test esi, esi", "je 4"))
    }
    @Test fun missingAlteredOrOutOfBoundsInitializationCannotBeAssumed() {
        assertNull(prefix("mov dword ptr [rax + 20], 0"))
        assertNull(prefix("mov dword ptr [rax + 20], $bits", "mov qword ptr [rax + 52], 0"))
        assertNull(prefix("mov dword ptr [rsi + 20], $bits"))
        assertNull(prefix())
    }
    @Test fun onlyIndependentlyImmutableImageLoadsMayCrossThePrivatePrefix() {
        val f = function("call 100", "vmovdqu ymm0, ymmword ptr [rip + 4094]", "mov dword ptr [rax + 20], $bits", "call 200", "ret")
        assertTrue(f.unsupported.isEmpty())
        val calls = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
        val bytes = { e: Expr, width: Int -> constant(e)?.let { v -> ByteArray(width) { (v ushr (8 * it)).toByte() } } }
        assertNull(D.prefix(f, calls.first().site, calls.last().site, recipe, bytes))
        assertEquals(1, assertNotNull(D.prefix(f, calls.first().site, calls.last().site, recipe, bytes) { e ->
            (e as? Expr.Load)?.address == Expr.Const(4096, 8)
        }).size)
    }
    @Test fun unsupportedNativeInstructionsCannotProveAPrivatePrefix() {
        val f = function("call 100", "mov ecx, dword ptr [4096]", "mov dword ptr [rax + 20], $bits", "call 200", "ret")
        assertTrue(f.unsupported.isNotEmpty())
        val calls = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
        assertNull(D.prefix(f, calls.first().site, calls.last().site, recipe, { e, width ->
            constant(e)?.let { v -> ByteArray(width) { (v ushr (8 * it)).toByte() } }
        }))
    }
}
