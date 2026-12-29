package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.codegen.PlatformBytecode as B
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class InitializerFlagReaderTest {
    private fun code(info: Int = 104, flag: Int = 20) = listOf(
        "mov esi, dword ptr [rdi + $info]", "cmp byte ptr [r14 + rsi*8 + $flag], 0", "je 7",
        "call 200", "call 300", "call 200", "jmp 7", "ret", "ud2")
    private fun function(code: List<String>, exceptions: Boolean = false): SsaFunction {
        val instructions = code.mapIndexed { i, text -> NativeValueFlow.Instruction(i.toLong(), 1,
            text.substringBefore(' '), text.substringAfter(' ', "")) }
        val flow = NativeValueFlow.create(instructions,
            exceptionTargets = if (exceptions) mapOf(3L to setOf(8L), 4L to setOf(8L), 5L to setOf(8L)) else emptyMap())!!
        return SsaBuilder(flow).build()
    }
    private fun inspect(code: List<String>, exceptions: Boolean = false, marker: Boolean = true) =
        InitializerFlagReader.flagOffset(function(code, exceptions), 104, 40) { marker && it.map { c -> c.target } == listOf(200L, 300L, 200L) }
    @Test fun directClassArgumentAndTypedInfoLoadBindTheFlag() {
        assertEquals(20, inspect(code()))
        assertEquals(28, inspect(code(flag = 28), true))
        assertEquals(5, InitializerFlagReader.flagOffset(function(code(88, 5)), 88, 24) { true })
    }
    @Test fun unknownClassRootsFieldOffsetsAndMemoryWidthsReject() {
        for ((index, text) in listOf(0 to "mov esi, dword ptr [rdx + 104]",
                0 to "mov esi, dword ptr [rdi + 100]", 0 to "mov rsi, qword ptr [rdi + 104]",
                1 to "cmp word ptr [r14 + rsi*8 + 20], 0", 1 to "cmp byte ptr [r14 + rsi*8 + 20], 1",
                1 to "cmp byte ptr [r14 + rsi*4 + 20], 0"))
            assertNull(inspect(code().toMutableList().also { it[index] = text }))
        assertNull(inspect(code(flag = 40)))
        assertNull(inspect(code(flag = 3)))
    }
    @Test fun markerCallsCannotBeSkippedReorderedOrSubstituted() {
        assertNull(inspect(code(), marker = false))
        for ((index, text) in listOf(4 to "nop", 4 to "call 200", 6 to "jmp 8", 4 to "je 7",
                4 to "mov dword ptr [rdx], eax"))
            assertNull(inspect(code().toMutableList().also { it[index] = text }))
        val f = function(code()); f.blocks.getValue(3).pred.add(99)
        assertNull(InitializerFlagReader.flagOffset(f, 104, 40) { true })
    }
    private fun method() = B.methods("java.io.ObjectStreamClass").single {
        it.name == "computeDefaultSUID" && it.descriptor == "(Ljava/lang/Class;)J"
    }
    @Test fun theActualPlatformBytecodeBindsAllThreeMarkerCalls() {
        val m = method(); val calls = assertNotNull(InitializerFlagReader.markerCalls(m))
        assertEquals(3, calls.size)
        assertEquals(listOf("writeUTF", "writeInt", "writeUTF"), calls.map { at -> m.instructions.single { it.offset == at }.member!!.name })
    }
    private fun edit(change: (B.Instruction) -> Unit): B.Method {
        val m = method()
        return m.copy(instructions = m.instructions.map { i -> i.copy().also {
            it.local = i.local; it.intConstant = i.intConstant; it.branchTarget = i.branchTarget; change(it)
        } })
    }
    @Test fun theBytecodeMustSkipExactlyTheMarkerOnFalse() {
        val m = method(); val call = m.instructions.indexOfFirst { it.member?.name == "hasStaticInitializer" }
        val branch = m.instructions[call + 1].offset
        assertNull(InitializerFlagReader.markerCalls(edit { if (it.offset == branch) it.branchTarget = 0 }))
        assertNull(InitializerFlagReader.markerCalls(edit { if (it.offset == branch) it.branchTarget = null }))
        assertNull(InitializerFlagReader.markerCalls(edit { if (it.intConstant == 8) it.intConstant = 9 }))
        assertNull(InitializerFlagReader.markerCalls(edit { if (it.local == 0) it.local = 1 }))
    }
}
