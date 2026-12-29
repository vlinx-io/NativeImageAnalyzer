package io.vlinx.image.analyzer.test
import org.junit.jupiter.api.Test
import io.vlinx.image.analyzer.ir1.analysis.*
class NativeContinuationFlagsTest {
 @Test fun completeAndPartialFlagWriters() {
 fun f(vararg code:String)=NativeValueFlow.create(code.mapIndexed { n,s -> NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
 check(NativeContinuationFlags.unused(f("mov eax, ebx","sub ecx, 1","jz 4","ret","ret"),0))
 check(!NativeContinuationFlags.unused(f("inc ecx","adc eax, 0","ret"),0))
 check(!NativeContinuationFlags.unused(f("dec ecx","jc 3","ret","ret"),0))
 check(!NativeContinuationFlags.unused(f("shl eax, 0","jc 3","ret","ret"),0))
 check(!NativeContinuationFlags.unused(f("cmovz eax, ebx","ret"),0))
 check(!NativeContinuationFlags.unused(f("call 100","ret"),0))
 check(!NativeContinuationFlags.unused(f("jmp 100"),0))
 check(NativeContinuationFlags.unused(f("lea rax, [rbx + 8]","mov dword ptr [rax], ecx","test edx, edx","ret"),0))

}

}
