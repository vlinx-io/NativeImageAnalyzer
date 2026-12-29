package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeStaticInitializationTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, text ->
        NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    @Test fun referenceStoreMustReachEveryReturn() {
        assertTrue(NativeStaticInitialization.everyReturnContainsStore(flow("mov dword ptr [r14 + 108], 42", "ret"), 0, 108, 100))
        assertFalse(NativeStaticInitialization.everyReturnContainsStore(flow("test eax, eax", "je 3", "mov dword ptr [r14 + 108], 42", "ret"), 2, 108, 100))
    }

    @Test fun aliasWritesAndCallsInvalidateTheStore() {
        for (effect in listOf("mov dword ptr [rdi], 0", "mov byte ptr [r14 + 110], 0", "call 1000")) {
            assertFalse(NativeStaticInitialization.everyReturnContainsStore(flow("mov dword ptr [r14 + 108], 42", effect, "ret"), 0, 108, 100), effect)
        }
        assertTrue(NativeStaticInitialization.everyReturnContainsStore(flow("mov dword ptr [r14 + 108], 42", "mov dword ptr [r14 + 112], 0", "ret"), 0, 108, 100))
    }

    @Test fun knownReferenceNullTestsUseNativeDefinitionsAndWidth() {
        val refs = mapOf(108L to 8192L)
        assertEquals(mapOf(2L to false), NativeStaticInitialization.nonNullBranches(flow("mov edi, dword ptr [r14 + 108]", "test edi, edi", "je 4", "nop", "ret"), refs))
        assertEquals(mapOf(2L to true), NativeStaticInitialization.nonNullBranches(flow("mov edi, dword ptr [r14 + 108]", "test edi, edi", "jne 4", "nop", "ret"), refs))
        for (test in listOf("test dil, dil", "test esi, esi", "test edi, 1")) {
            assertTrue(NativeStaticInitialization.nonNullBranches(flow("mov edi, dword ptr [r14 + 108]", test, "je 4", "nop", "ret"), refs).isEmpty())
        }
        assertTrue(NativeStaticInitialization.nonNullBranches(flow("mov edi, dword ptr [r14 + 108]", "xor edi, edi", "test edi, edi", "je 5", "nop", "ret"), refs).isEmpty())
    }
    @Test fun literalOutputsMustExecuteOnceAndInOrderOnEveryReturningPath() {
        val linear = flow("call 100", "call 200", "ret")
        assertTrue(NativeStaticInitialization.orderedOnce(linear, listOf(0, 1)))
        assertFalse(NativeStaticInitialization.orderedOnce(linear, listOf(1, 0)))
        assertFalse(NativeStaticInitialization.orderedOnce(flow("test eax, eax", "je 3", "call 100", "ret"), listOf(2)))
        assertFalse(NativeStaticInitialization.orderedOnce(flow("call 100", "test eax, eax", "jne 0", "ret"), listOf(0)))
    }

}
