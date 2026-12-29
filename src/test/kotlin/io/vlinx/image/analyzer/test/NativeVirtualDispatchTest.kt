package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
class NativeVirtualDispatchTest {
 private val code=listOf("mov edi, dword ptr [r14 + 100]","mov eax, dword ptr [r14 + rdi*8]","shr eax, 5","mov rax, qword ptr [r14 + rax*8 + 80]","lea rdi, [r14 + rdi*8]","call rax","ret")
 private fun flow(code:List<String>)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
 @Test fun theDispatchMustUseTheHubOfTheActualReceiver() {
  check(NativeVirtualDispatch.prove(flow(code),5))
  for((at,value) in listOf(1 to "mov eax, dword ptr [r14 + rdi*8 + 4]",2 to "shr eax, 6",3 to "mov rax, qword ptr [r14 + rax*4 + 80]",3 to "mov rax, qword ptr [r14 + rax*8 + 81]",4 to "lea rdi, [r14 + rdx*8]",4 to "lea rdi, [r14 + rdi*4]")) {
   check(!NativeVirtualDispatch.prove(flow(code.toMutableList().also{it[at]=value}),5))
  }
 }
 @Test fun anArbitraryIndirectCallIsNotAJavaVirtualDispatch() {
  check(!NativeVirtualDispatch.prove(flow(listOf("mov rax, qword ptr [rdi]","call rax","ret")),1))
 }
}
