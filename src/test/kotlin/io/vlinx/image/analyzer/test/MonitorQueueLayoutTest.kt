package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class MonitorQueueLayoutTest {
    private fun code(next: Int = 8, status: Int = 16) = listOf(
        "mov edi, dword ptr [rdi + $next]", "mov ecx, dword ptr [r14 + rdi*8 + $status]",
        "mov edx, ecx", "and edx, -2", "mov eax, ecx",
        "lock cmpxchg dword ptr [r14 + rdi*8 + $status], edx", "ret")
    private fun inspect(lines: List<String>): MonitorQueueLayout? {
        val flow = NativeValueFlow.create(lines.mapIndexed { index, text ->
            val op = if (text.startsWith("lock ")) "lock cmpxchg" else text.substringBefore(' ')
            NativeValueFlow.Instruction(index.toLong(), 1, op, text.removePrefix(op).trim())
        })!!
        return MonitorQueueLayout.fromSignal(flow, SsaBuilder(flow).build())
    }
    @Test fun learnsOffsetsFromAtomicQueueStorage() {
        assertEquals(MonitorQueueLayout(8, 16), inspect(code()))
        assertEquals(MonitorQueueLayout(20, 28), inspect(code(20, 28)))
    }
    @Test fun requiresTheSameNodeStatusAndExpectedValue() {
        assertNull(inspect(code().toMutableList().also { it[4] = "mov eax, 9" }))
        assertNull(inspect(code().toMutableList().also { it[3] = "and edx, -3" }))
        assertNull(inspect(code().toMutableList().also { it[0] = "mov edi, dword ptr [rsi + 8]" }))
        assertNull(inspect(code().toMutableList().also { it[5] = "mov dword ptr [r14 + rdi*8 + 16], edx" }))
        assertNull(inspect(code().toMutableList().also { it[5] = "lock cmpxchg qword ptr [r14 + rdi*8 + 16], rdx" }))
        assertNull(inspect(code(16, 16)))
    }
}
