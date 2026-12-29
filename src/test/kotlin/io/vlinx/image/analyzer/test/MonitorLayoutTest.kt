package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class MonitorLayoutTest {
    private fun code(hub: Int = 120, owner: Int = 16, count: Int = 24, thread: Int = 64) = listOf(
        "mov eax, dword ptr [rsi]", "shr eax, 5",
        "movsx ebx, word ptr [r14 + rax*8 + $hub]", "movsx rbx, bx",
        "mov edi, dword ptr [rsi + rbx]", "mov rdx, qword ptr [r15 + $thread]",
        "xor eax, eax", "lock cmpxchg qword ptr [r14 + rdi*8 + $owner], rdx",
        "mov eax, dword ptr [r14 + rdi*8 + $count]", "add eax, 1",
        "mov dword ptr [r14 + rdi*8 + $count], eax")

    private fun inspect(lines: List<String>): MonitorLayout? {
        val flow = NativeValueFlow.create((lines + "ret").mapIndexed { index, text ->
            val op = if (text.startsWith("lock ")) "lock cmpxchg" else text.substringBefore(' ')
            NativeValueFlow.Instruction(index.toLong(), 1, op, text.removePrefix(op).trim())
        })!!
        return MonitorLayout.fromEnter(flow, SsaBuilder(flow).build(), Loc.Reg("rsi"))
    }

    @Test fun layoutComesFromTheHubOwnerCounterAndThreadInstructions() {
        assertEquals(MonitorLayout(120, 16, 24, 64), inspect(code()))
        assertEquals(MonitorLayout(88, 32, 44, 80), inspect(code(88, 32, 44, 80)))
        assertEquals(MonitorLayout(120, 16, 24, 64), inspect(code().toMutableList().also {
            it[8] = "mov eax, 1"; it[9] = "add eax, dword ptr [r14 + rdi*8 + 24]"
        }))
    }

    @Test fun ordinaryStoresAndOtherThreadSourcesAreNotMonitorOwnershipProof() {
        assertNull(inspect(code().toMutableList().also { it[7] = "mov qword ptr [r14 + rdi*8 + 16], rdx" }))
        assertNull(inspect(code().toMutableList().also { it[5] = "mov rdx, qword ptr [r13 + 64]" }))
        assertNull(inspect(code().toMutableList().also { it[6] = "mov eax, 3" }))
    }

    @Test fun headerAndMonitorMustComeFromTheSameObjectWithTheActualWidths() {
        assertNull(inspect(code().toMutableList().also { it[0] = "mov eax, dword ptr [rdx]" }))
        assertNull(inspect(code().toMutableList().also { it[4] = "movzx edi, word ptr [rsi + rbx]" }))
        assertNull(inspect(code().toMutableList().also { it[2] = "movzx ebx, word ptr [r14 + rax*8 + 120]"; it[3] = "mov ebx, ebx" }))
    }

    @Test fun conflictingLayoutsAndOverlappingCounterStorageAreRejected() {
        assertNull(inspect(code() + code(88, 32, 44, 80)))
        assertNull(inspect(code(count = 20)))
        assertNull(inspect(code().toMutableList().also { it[9] = "add eax, 2" }))
    }
}
