package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*
class NativeRegionOutputsTest {
    private fun flow(vararg code:String)=NativeValueFlow.create(code.mapIndexed { n,s ->
        NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
    })!!
    @Test fun unusedFloatingResultDiesAtAProvedIntegerOnlyCall() {
        val f=flow("movsd xmm0, qword ptr [rdi]", "call 100", "ret")
        assertEquals(emptySet(),NativeRegionOutputs.live(f,0,1,callInputs={setOf("rdi")}){emptySet()})
    }
    @Test fun deallocatedLocalSlotDoesNotBecomeATailCallArgument() {
        val f=flow("sub rsp, 32", "mov qword ptr [rsp + 16], rax", "add rsp, 32", "jmp 100")
        assertEquals(emptySet(),NativeRegionOutputs.live(f,1,2){emptySet()})
    }

    @Test fun implicitFloatingArgumentAndReturnAreReads() {
        val f=flow("movsd xmm0, qword ptr [rdi]", "call 100", "ret")
        assertEquals(setOf(NativeValueFlow.Location.Register("xmm0")),NativeRegionOutputs.live(f,0,1){emptySet()})
        val returned=flow("mov eax, 1", "ret")
        assertEquals(setOf(NativeValueFlow.Location.Register("rax")),NativeRegionOutputs.live(returned,0,1){emptySet()})
    }

    @Test fun survivingRegisterAndSpillExcludeOverwrittenScratch() {
        val f=flow("mov eax, 1","mov ecx, 2","mov dword ptr [rsp + 16], ecx","mov eax, 3","cmp ecx, eax","mov edx, dword ptr [rsp + 16]","ret")
        assertEquals(setOf(NativeValueFlow.Location.Register("rcx"),NativeValueFlow.Location.Stack(16,4)),
            NativeRegionOutputs.live(f,0,3){emptySet()})
    }
    @Test fun partialOverwriteKeepsTheRemainingBytesLive() {
        val f=flow("mov qword ptr [rsp + 16], rax","mov dword ptr [rsp + 16], 0","mov rax, qword ptr [rsp + 16]","ret")
        assertEquals(setOf(NativeValueFlow.Location.Stack(16,8)),NativeRegionOutputs.live(f,0,1){emptySet()})
    }
    @Test fun implicitCalleeReadAndUnknownContractCannotBeDiscarded() {
        val f=flow("mov dword ptr [rsp + 16], eax","call 100","ret")
        assertNull(NativeRegionOutputs.live(f,0,1){null})
        assertEquals(setOf(NativeValueFlow.Location.Stack(16,4)),NativeRegionOutputs.live(f,0,1){setOf(NativeValueFlow.Location.Stack(16,4))})
        assertEquals(emptySet(),NativeRegionOutputs.live(f,0,1){emptySet()})
    }
    @Test fun stackPositionChangesDoNotLoseTheSpill() {
        val f=flow("mov dword ptr [rsp + 16], eax","sub rsp, 8","mov eax, dword ptr [rsp + 24]","add rsp, 8","ret")
        assertEquals(setOf(NativeValueFlow.Location.Stack(16,4)),NativeRegionOutputs.live(f,0,1){emptySet()})
    }

    @Test fun arithmeticAndConditionalWritesReadThePreviousValue() {
        for (instruction in listOf("add ecx, 1", "imul ecx, edx", "cmovz ecx, edx")) {
            val f = flow("mov ecx, 7", instruction, "xor eax, eax", "ret")
            assertEquals(setOf(NativeValueFlow.Location.Register("rcx")), NativeRegionOutputs.live(f, 0, 1) { emptySet() })
        }
    }
    @Test fun fullOverwriteAndZeroIdiomKillThePreviousValue() {
        for (instruction in listOf("mov ecx, edx", "xor ecx, ecx", "sub ecx, ecx")) {
            val f = flow("mov ecx, 7", instruction, "xor eax, eax", "ret")
            assertEquals(emptySet(), NativeRegionOutputs.live(f, 0, 1) { emptySet() })
        }
    }
}
