package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeCopyControlTest {
    private fun proof(test:String,branch:String):Boolean {
        val flow=NativeValueFlow.create(listOf("mov ecx, dword ptr [rdi + 4]",test,branch,"mov rbx, 0",
            "mov ebp, dword ptr [rdx + rbx*4]","mov dword ptr [rsi + rbx*4], ebp","inc rbx","cmp rbx, rcx","jl 4","ret").mapIndexed { n,s ->
                NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
            })!!
        return NativeCopyControl.prove(flow,0,NativeForwardArrayCopy.prove(flow,4)!!,NativeScalarFlow(flow).value(1,"ecx")!!){false}
    }
    @Test fun zeroLengthSkipsTheBodyButNonzeroLengthCopies() { assertTrue(proof("test ecx, ecx","je 9")) }
    @Test fun extraPathCannotBypassZeroLengthGuard() {
        val code=listOf("mov ecx, dword ptr [rdi + 4]", "test eax, eax", "je 5", "test ecx, ecx", "je 11",
            "mov rbx, 0", "mov ebp, dword ptr [rdx + rbx*4]", "mov dword ptr [rsi + rbx*4], ebp",
            "inc rbx", "cmp rbx, rcx", "jl 6", "ret")
        val flow=NativeValueFlow.create(code.mapIndexed { n,s ->
            NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))
        })!!
        assertFalse(NativeCopyControl.prove(flow,0,NativeForwardArrayCopy.prove(flow,6)!!,
            NativeScalarFlow(flow).value(3,"ecx")!!){false})
    }
    @Test fun wrongValueOrInvertedGuardReject() {
        assertFalse(proof("test edx, edx","je 9"))
        assertFalse(proof("test ecx, ecx","jne 9"))
    }
}
