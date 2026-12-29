package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeUnusedParameter
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeUnusedParameterTest {
    private fun prove(vararg code: String): Boolean {
        val flow = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        return NativeUnusedParameter.prove(flow, "rsi")
    }
    @Test fun readOrCallBeforeOverwriteKeepsTheArgument() {
        assertFalse(prove("test esi, esi", "ret"))
        assertFalse(prove("call 100", "ret"))
        assertFalse(prove("mov rax, rsi", "xor esi, esi", "ret"))
        assertFalse(prove("mov sil, 0", "call 100", "ret"))
    }
    @Test fun fullOverwriteMustCoverEveryPath() {
        assertTrue(prove("mov esi, 0", "call 100", "ret"))
        assertFalse(prove("test eax, eax", "je 3", "mov esi, 0", "call 100", "ret"))
    }
}
