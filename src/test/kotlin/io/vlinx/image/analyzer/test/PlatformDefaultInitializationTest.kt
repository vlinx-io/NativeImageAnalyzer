package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode as B
import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformDefaultInitializationTest {
    private val parents = mapOf("java.util.LinkedHashMap" to "java.util.HashMap", "java.util.HashMap" to "java.util.AbstractMap",
        "java.util.AbstractMap" to "java.lang.Object")
    private val factor = B.Member("java.util.HashMap", "loadFactor", "F")
    private fun constants(edit: (String, List<B.Method>) -> List<B.Method> = { _, methods -> methods }) =
        PlatformDefaultInitialization.constants("java.util.LinkedHashMap", parents::get) { name -> edit(name, B.methods(name)) }
    @Test fun actualPlatformConstructorsProduceTheFloatAndBooleanConstants() {
        val values = assertNotNull(constants())
        assertEquals(0.75f.toRawBits().toLong(), values.single { it.field == factor }.bits)
        assertEquals(0L, values.single { it.field.name == "accessOrder" }.bits)
        assertEquals(listOf(factor), values.filter { it.bits != 0L }.map { it.field })
    }
    @Test fun missingAncestorOrDifferentSuperInvocationRejects() {
        assertNull(PlatformDefaultInitialization.constants("java.util.LinkedHashMap", { null }, B::methods))
        assertNull(constants { name, methods -> if (name == "java.util.AbstractMap") emptyList() else methods })
    }
    @Test fun additionalCallsBranchesHandlersOrNonconstantWritesReject() {
        for (opcode in listOf(184, 153, 178, 43)) assertNull(constants { name, methods ->
            if (name != "java.util.HashMap") methods else methods.map { m ->
                if (m.name == "<init>" && m.descriptor == "()V") m.copy(instructions = m.instructions.toMutableList().also {
                    it.add(it.lastIndex, B.Instruction(100, opcode))
                }) else m
            }
        })
        assertNull(constants { name, methods -> if (name != "java.util.HashMap") methods else methods.map { m ->
            if (m.name == "<init>" && m.descriptor == "()V") m.copy().also { it.hasExceptionHandlers = true } else m
        } })
    }
    private fun constructor() = B.methods("java.util.HashMap").single { it.name == "<init>" && it.descriptor == "(IF)V" }
    private val signature = CoreSignature("java.util.HashMap", "<init>", listOf("int", "float"), "void", false, true, "(IF)V")
    @Test fun bytecodeDirectArgumentWriteSelectsItsActualAbiSlot() {
        assertEquals(Loc.Reg("xmm0"), PlatformDefaultInitialization.floatingParameter(constructor(), factor, signature))
        assertNull(PlatformDefaultInitialization.floatingParameter(constructor(), factor.copy(name = "different"), signature))
        assertNull(PlatformDefaultInitialization.floatingParameter(constructor(), factor, signature.copy(isStatic = true)))
        assertNull(PlatformDefaultInitialization.floatingParameter(constructor(), factor, signature.copy(descriptor = "(F)V")))
    }
    @Test fun additionalSameKindFieldOrChangedReceiverIsAmbiguous() {
        val m = constructor()
        assertNull(PlatformDefaultInitialization.floatingParameter(m.copy(instructions = m.instructions +
            B.Instruction(999, 181, factor.copy(name = "other"))), factor, signature))
        val at = m.instructions.indexOfFirst { it.opcode == 181 && it.member == factor }
        assertNull(PlatformDefaultInitialization.floatingParameter(m.copy(instructions = m.instructions.toMutableList().also {
            it[at - 2] = B.Instruction(998, 43)
        }), factor, signature))
    }
    @Test fun receiverEscapeOrBitcastIntoAnIntegerFieldCannotBindTheFloatField() {
        val m = constructor()
        val extra = listOf(B.Instruction(990, 42).also { it.local = 0 },
            B.Instruction(991, 36).also { it.local = 2 },
            B.Instruction(992, 184, B.Member("java.lang.Float", "floatToRawIntBits", "(F)I")),
            B.Instruction(995, 181, factor.copy(name = "bits", descriptor = "I")))
        assertNull(PlatformDefaultInitialization.floatingParameter(m.copy(instructions = m.instructions + extra), factor, signature))
        assertNull(PlatformDefaultInitialization.floatingParameter(m.copy(instructions = m.instructions +
            listOf(B.Instruction(990, 42).also { it.local = 0 }, B.Instruction(991, 184))), factor, signature))
    }
    private fun function(vararg code: String): SsaFunction {
        val instructions = code.mapIndexed { index, line -> NativeValueFlow.Instruction(index.toLong(), 1,
            line.substringBefore(' '), line.substringAfter(' ', "")) }
        return SsaBuilder(NativeValueFlow.create(instructions)!!).build()
    }
    private fun slot(vararg code: String) = PlatformDefaultInitialization.floatingSlot(function(*code), Loc.Reg("xmm0"))
    @Test fun nativeStoreBindsTheUnchangedReceiverAndFloatArgument() {
        assertEquals(20, slot("vmovss dword ptr [rdi + 20], xmm0", "ret"))
        assertEquals(36, slot("mov rax, rdi", "vmovss dword ptr [rax + 36], xmm0", "ret"))
    }
    @Test fun changedArgumentsReceiversWidthsOrDuplicateStoresReject() {
        assertNull(slot("vmovss dword ptr [rsi + 20], xmm0", "ret"))
        assertNull(slot("vmovss dword ptr [rdi + 20], xmm1", "ret"))
        assertNull(slot("vmovsd qword ptr [rdi + 20], xmm0", "ret"))
        assertNull(slot("vxorps xmm0, xmm0, xmm0", "vmovss dword ptr [rdi + 20], xmm0", "ret"))
        assertNull(slot("vmovss dword ptr [rdi + 20], xmm0", "vmovss dword ptr [rdi + 24], xmm0", "ret"))
    }
    private val bytes = ByteArray(4) { (0.75f.toRawBits() ushr (it * 8)).toByte() }
    private val recipe = PlatformDefaultInitialization.Recipe(56, mapOf(20 to bytes))
    private fun vector() = ByteArray(32).also { bytes.copyInto(it, 16) }
    @Test fun vectorAndSplitScalarWritesMustCoverEveryNonzeroField() {
        assertTrue(PlatformDefaultInitialization.matches(recipe, listOf(4 to vector(), 36 to ByteArray(20))))
        assertTrue(PlatformDefaultInitialization.matches(recipe, listOf(20 to bytes.copyOfRange(0, 2), 22 to bytes.copyOfRange(2, 4))))
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(4 to ByteArray(32))))
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(22 to bytes.copyOfRange(2, 4))))
    }
    @Test fun unexpectedBytesOverlapsHeadersAndOutOfBoundsReject() {
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(4 to vector().also { it[0] = 1 })))
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(4 to vector(), 20 to bytes)))
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(0 to ByteArray(4), 20 to bytes)))
        assertFalse(PlatformDefaultInitialization.matches(recipe, listOf(20 to bytes, 52 to ByteArray(8))))
        assertFalse(PlatformDefaultInitialization.matches(recipe, emptyList()))
    }
    private fun stores(vararg body: String): List<Stmt.Store>? {
        val f = function("call 100", *body)
        val site = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().first().site
        return PlatformDefaultInitialization.stores(f, site, recipe) { expression, width ->
            val value = ExpressionRoots().resolve(expression) as? Expr.Const
            value?.let { ByteArray(width) { index -> (it.value ushr (8 * index)).toByte() } }
        }
    }
    @Test fun theFreshPrivatePrefixStopsBeforePublicationAndOtherCalls() {
        assertEquals(1, assertNotNull(stores("mov dword ptr [rax + 20], 1061158912", "ret")).size)
        assertEquals(1, assertNotNull(stores("mov dword ptr [rax + 20], 1061158912", "mov qword ptr [rsi], rax", "ret")).size)
        assertEquals(1, assertNotNull(stores("mov dword ptr [rax + 20], 1061158912", "call 200", "ret")).size)
    }
    @Test fun publicationObservationCallsAndBranchesBeforeCompletionReject() {
        assertNull(stores("mov qword ptr [rsi], rax", "mov dword ptr [rax + 20], 1061158912", "ret"))
        assertNull(stores("mov ecx, dword ptr [rax + 20]", "mov dword ptr [rax + 20], 1061158912", "ret"))
        assertNull(stores("call 200", "mov dword ptr [rax + 20], 1061158912", "ret"))
        assertNull(stores("test esi, esi", "je 4", "mov dword ptr [rax + 20], 1061158912", "ret"))
        assertNull(stores("mov dword ptr [rax + 20], ecx", "ret"))
    }
}
