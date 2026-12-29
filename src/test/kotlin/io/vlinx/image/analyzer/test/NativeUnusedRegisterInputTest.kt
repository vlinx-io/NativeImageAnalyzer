package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
class NativeUnusedRegisterInputTest {
 private fun flow(vararg code:String)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
 @Test fun onlyCompleteIndependentWritesDiscardAnInput() {
  for(i in listOf("mov r8d, 0","xor r8d, r8d"))check(NativeUnusedRegisterInput.prove(flow(i,"call 100","ret"),"r8"))
  for(i in listOf("add r8d, 0","cmovz r8d, eax","mov r8w, 0","mov r8, qword ptr [r8]"))check(!NativeUnusedRegisterInput.prove(flow(i,"ret"),"r8"))
  check(!NativeUnusedRegisterInput.prove(flow("cmp eax, 0","je 3","mov r8, 0","cmp r8, 1","ret"),"r8"))
 }
 @Test fun callsAndExternalExitsRequireTheirOwnContracts() {
  check(!NativeUnusedRegisterInput.prove(flow("call 100","mov r8, 0","ret"),"r8"))
  check(!NativeUnusedRegisterInput.prove(flow("jmp 100"),"r8"))
  check(NativeUnusedRegisterInput.prove(flow("jle 100","mov r8, 0","ret"),"r8"){it==100L})
  check(NativeUnusedRegisterInput.prove(flow("call 100","mov r8, 0","ret"),"r8",{emptySet()},{false}))
  check(!NativeUnusedRegisterInput.prove(flow("call 100","mov r8, 0","ret"),"r8",{setOf("r8")},{false}))
  check(!NativeUnusedRegisterInput.prove(flow("call 100","cmp r8, 1","ret"),"r8",{emptySet()},{false}))
 }
 @Test fun implicitReturnsAndNopOperandsAreDistinguished() {
  check(!NativeUnusedRegisterInput.prove(flow("ret"),"rax"))
  check(!NativeUnusedRegisterInput.prove(flow("ret"),"xmm0"))
  check(NativeUnusedRegisterInput.prove(flow("nop dword ptr [r8]","ret"),"r8"))
 }
}
