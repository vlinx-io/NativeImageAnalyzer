package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeHiddenRegisterRead
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeHiddenRegisterReadTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i,text ->
        NativeValueFlow.Instruction(i.toLong(),1,text.substringBefore(' '),text.substringAfter(' ',""))
    })!!

    @Test fun removedReloadStartsADifferentLifetimeFromAnEarlierCounter() {
        val f=graph("mov ecx, 2","inc ecx","mov rcx, qword ptr [rsp + 8]","mov rdx, qword ptr [rcx + 8]","ret")
        assertTrue(NativeHiddenRegisterRead.replaced(f,3,"rcx",setOf(0,1)))
        assertFalse(NativeHiddenRegisterRead.replaced(f,3,"rcx",setOf(0,1,2)))
        assertFalse(NativeHiddenRegisterRead.replaced(f,1,"rcx",setOf(0,1)))
    }

    @Test fun everyReachingDefinitionMustHaveBeenReplaced() {
        val f=graph("mov ecx, 2","je 3","mov rcx, qword ptr [rsp + 8]","mov rdx, qword ptr [rcx + 8]","ret")
        assertFalse(NativeHiddenRegisterRead.replaced(f,3,"rcx",setOf(0)))
        assertTrue(NativeHiddenRegisterRead.replaced(f,3,"rcx",emptySet()))
    }

    @Test fun PartialWritesEntryInputsAndCallsAreNotRemovedReloadProofs() {
        assertFalse(NativeHiddenRegisterRead.replaced(graph("mov cx, 2","mov rdx, qword ptr [rcx]","ret"),1,"rcx",emptySet()))
        assertFalse(NativeHiddenRegisterRead.replaced(graph("mov rdx, qword ptr [rcx]","ret"),0,"rcx",emptySet()))
        assertFalse(NativeHiddenRegisterRead.replaced(graph("call 100","mov rdx, qword ptr [rcx]","ret"),1,"rcx",emptySet()))
    }
}
