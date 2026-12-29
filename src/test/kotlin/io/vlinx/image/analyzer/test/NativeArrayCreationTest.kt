package io.vlinx.image.analyzer.test
import org.junit.jupiter.api.Test
import io.vlinx.image.analyzer.ir1.analysis.*
import io.vlinx.image.analyzer.ir0.analysis.data.NativeArrayCreation
class NativeArrayCreationTest {
 @Test fun nopOperandsAndProvedTailSafepointsDoNotReadUpperBits() {
 fun f(vararg c:String)=NativeValueFlow.create(c.mapIndexed { n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
 check(NativeRegisterUpperBits.unused(f("nop dword ptr [rdi]","ret"),0,"rdi"){emptySet()})
 val tail=f("cmp edi, 0","jle 100","ret")
 check(!NativeRegisterUpperBits.unused(tail,0,"rdi"){emptySet()})
 check(NativeRegisterUpperBits.unused(tail,0,"rdi",{emptySet()},{it==100L}))
 check(!NativeRegisterUpperBits.unused(tail,0,"rdi",{emptySet()},{false}))
 check(!NativeRegisterUpperBits.unused(f("jmp 100"),0,"rax",{emptySet()},{true}))
 check(!NativeRegisterUpperBits.unused(f("mov eax, dword ptr [rdi]","jmp 100"),0,"rdi",{emptySet()},{true}))
 }
 @Test fun arrayRanksAndUpperBitLifetimes() {
 fun f(vararg c:String)=NativeValueFlow.create(c.mapIndexed { n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
 check(NativeArrayCreation("[I","n").toString()=="new int[n]")
 check(NativeArrayCreation("[[I","n").toString()=="new int[n][]")
 check(NativeArrayCreation("[Ljava.lang.Long;","n").toString()=="new java.lang.Long[n]")
 check(NativeRegisterUpperBits.unused(f("cmp edi, 2","mov rdi, 0","ret"),0,"rdi"){emptySet()})
 check(!NativeRegisterUpperBits.unused(f("cmp rdi, 2","ret"),0,"rdi"){emptySet()})
 check(!NativeRegisterUpperBits.unused(f("mov eax, dword ptr [rdi]","ret"),0,"rdi"){emptySet()})
 check(NativeRegisterUpperBits.unused(f("add edi, 1","cmp rdi, 2","ret"),0,"rdi"){emptySet()})
 check(!NativeRegisterUpperBits.unused(f("call 100","cmp rdi, 2","ret"),0,"rdi"){emptySet()})
 check(!NativeRegisterUpperBits.unused(f("call 100","ret"),0,"rdi"){null})
 check(!NativeRegisterUpperBits.unused(f("call 100","ret"),0,"rdi"){setOf("rdi")})
 check(!NativeRegisterUpperBits.unused(f("cmovz edi, esi","cmp rdi, 2","ret"),0,"rdi"){emptySet()})
 check(!NativeRegisterUpperBits.unused(f("shl edi, 0","cmp rdi, 2","ret"),0,"rdi"){emptySet()})
}
}
