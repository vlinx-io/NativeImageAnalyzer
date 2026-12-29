package io.vlinx.image.analyzer.test

import org.junit.jupiter.api.Test
import io.vlinx.image.analyzer.ir1.analysis.*
class NativeArrayReferenceRootTest {
 @Test fun copiesSpillsAndInvalidProvenance() {
 fun f(vararg code:String)=NativeValueFlow.create(code.mapIndexed { n,s -> NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
 fun root(flow:NativeValueFlow,at:Long,reg:String,loads:Set<Long> = setOf(0L))=NativeArrayReferenceRoot.find(flow,at,reg,loads)
 val copied=f("mov ebx, dword ptr [rax + rcx*4 + 8]","mov edi, ebx","lea rsi, [r14 + rdi*8]","ret")
 check(root(copied,3,"rsi")==NativeArrayReferenceRoot.Root(0,NativeValueFlow.Encoding.ADDRESS))
 val spill=f("mov ebx, dword ptr [rax + 8]","mov dword ptr [rsp + 16], ebx","call 100","mov ebx, dword ptr [rsp + 16]","lea rsi, [r14 + rbx*8]","ret")
 check(root(spill,5,"rsi")==NativeArrayReferenceRoot.Root(0,NativeValueFlow.Encoding.ADDRESS))
 val truncated=f("mov ebx, dword ptr [rax + 8]","lea rsi, [r14 + rbx*8]","mov esi, esi","ret")
 check(root(truncated,3,"rsi")==null)
 val partial=f("mov ebx, dword ptr [rax + 8]","mov dword ptr [rsp + 16], ebx","mov byte ptr [rsp + 16], 0","mov ebx, dword ptr [rsp + 16]","ret")
 check(root(partial,4,"rbx")==null)
 val ambiguous=f("test eax, eax","jz 4","mov ebx, dword ptr [rdi + 8]","jmp 5","mov ebx, dword ptr [rdi + 12]","ret")
 check(root(ambiguous,5,"rbx",setOf(2L,4L))==null)
 val unknown=f("mov ebx, dword ptr [rax + 8]","call 100","ret")
 check(root(unknown,2,"rbx")==null)
 val scale=f("mov ebx, dword ptr [rax + 8]","lea rsi, [r14 + rbx*4]","ret")
 check(root(scale,2,"rsi")==null)
 val entry=f("mov edi, ebx","ret");check(root(entry,1,"rdi",emptySet())==null)

}

}
