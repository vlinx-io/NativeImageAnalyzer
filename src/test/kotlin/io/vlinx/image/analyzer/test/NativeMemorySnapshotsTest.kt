package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeMemorySnapshots
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeMemorySnapshotsTest {
    private fun source(vararg code: String, loads: Set<Long> = setOf(0, 1)): String? {
        val flow = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        return NativeMemorySnapshots.source(flow, code.lastIndex.toLong(), loads)
    }

    @Test fun aSwapUsesTheOldElementAfterAnAliasingWrite() {
        assertEquals("rbx", source("mov ebx, dword ptr [rax + 8]", "mov esi, dword ptr [rax + 12]",
            "mov dword ptr [rax + 8], esi", "mov dword ptr [rax + 12], ebx"))
    }

    @Test fun clobberedMissingAndTruncatedLoadsAreNotRestored() {
        assertNull(source("mov ebx, dword ptr [rax + 8]", "call 1000", "mov dword ptr [rax + 12], ebx"))
        assertNull(source("mov ebx, dword ptr [rax + 8]", "mov dword ptr [rax + 12], ebx", loads = emptySet()))
        assertNull(source("mov rbx, qword ptr [rax + 8]", "mov dword ptr [rax + 12], ebx"))
        assertNull(source("mov ebx, dword ptr [rax + 8]", "add ebx, 1", "mov dword ptr [rax + 12], ebx"))
    }
}
