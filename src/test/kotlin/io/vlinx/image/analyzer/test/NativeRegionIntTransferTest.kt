package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test

class NativeRegionIntTransferTest {
 private fun flow(vararg code:String)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
 private fun delta(vararg code:String)=NativeRegionIntTransfer.delta(flow(*code),1,code.size.toLong()-1,"eax")
 @Test fun scheduledIntUpdatesSurviveCallsAndAgreeAcrossBranches() {
  check(delta("mov eax, 0","inc eax","ret")==1)
  check(delta("mov eax, 0","add eax, 2147483647","inc eax","ret")==Int.MIN_VALUE)
  check(delta("mov eax, 0","mov dword ptr [rsp + 8], eax","call 100","mov eax, dword ptr [rsp + 8]","inc eax","ret")==1)
  check(delta("mov eax, 0","test edi, edi","je 5","inc eax","jmp 6","inc eax","ret")==1)
  check(delta("mov eax, 0","nop","test edi, edi","jne 2","inc eax","ret")==1)
 }
 @Test fun conflictingAndUnprovedUpdatesFailClosed() {
  check(delta("mov eax, 0","test edi, edi","je 5","inc eax","jmp 6","dec eax","ret")==null)
  check(delta("mov eax, 0","call 100","inc eax","ret")==null)
  check(delta("mov eax, 0","mov ax, 1","ret")==null)
  check(delta("mov eax, 0","cmove eax, ecx","ret")==null)
  check(delta("mov eax, 0","inc eax","test edi, edi","jne 1","ret")==null)
  check(delta("mov eax, 0","nop","inc eax","test edi, edi","jne 2","ret")==null)
  check(delta("mov eax, 0","mov dword ptr [rsp + 8], eax","mov word ptr [rsp + 10], 0","mov eax, dword ptr [rsp + 8]","ret")==null)
  check(delta("mov eax, 0","sub rsp, 8","inc eax","ret")==null)
 }
 @Test fun normalRegisterPreservationDoesNotProveExceptionEdgePreservation() {
  val original=flow("mov eax, 0","call 100","inc eax","ret")
  val saved=mapOf(1L to setOf("rax"))
  val normal=NativeValueFlow.create(original.instructions.values.toList(),preservedCalls=saved)!!
  check(NativeRegionIntTransfer.delta(normal,1,3,"eax")==1)
  val handler=NativeValueFlow.create(original.instructions.values.toList(),preservedCalls=saved,exceptionTargets=mapOf(1L to setOf(3L)))!!
  check(NativeRegionIntTransfer.delta(handler,1,3,"eax")==null)
 }
 @Test fun stackFencesAndEntryParameterAliasesAreDistinctFromChangedValues() {
  val instructions=listOf(NativeValueFlow.Instruction(0,1,"nop",""),NativeValueFlow.Instruction(1,1,"lock add","dword ptr [rsp], 0"),NativeValueFlow.Instruction(2,1,"ret",""))
  val fence=NativeValueFlow.create(instructions)!!
  check(NativeRegionIntTransfer.delta(fence,1,2,"dword ptr [rsp]")==0)
  val changed=NativeValueFlow.create(instructions.map{if(it.address==1L)it.copy(operands="dword ptr [rsp], 1") else it})!!
  check(NativeRegionIntTransfer.delta(changed,1,2,"dword ptr [rsp]")==null)
  check(NativeRegionIntTransfer.delta(flow("mov dword ptr [rsp + 8], edi","nop","mov edi, dword ptr [rsp + 8]","ret"),1,3,"edi")==0)
  check(NativeRegionIntTransfer.delta(flow("mov dword ptr [rsp + 8], esi","nop","mov edi, dword ptr [rsp + 8]","ret"),1,3,"edi")==null)
  check(NativeRegionIntTransfer.delta(flow("mov dword ptr [rsp + 8], edi","inc edi","nop","mov edi, dword ptr [rsp + 8]","ret"),2,4,"edi")==null)
 }

}
