package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test

class NativeIndirectRegionOutputsTest {
 private fun flow(vararg code:String)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
 private fun live(flow:NativeValueFlow,end:Long,inputs:Set<String>?)=NativeRegionOutputs.live(flow,0,end,{emptySet()},{emptySet()},{false},emptySet(),{_,_->false},{inputs}){emptySet()}
 @Test fun unknownIndirectCallsCannotAuthorizeRegionReplacement() {
  val code=flow("mov eax, 1","call rbx","mov ecx, eax","ret")
  check(live(code,2,null)==null)
  check(live(code,2,setOf("rdi"))==setOf(NativeValueFlow.Location.Register("rax")))
 }
 @Test fun anInputContractDoesNotProveRegisterClobbering() {
  val code=flow("mov edi, 1","nop","call rbx","mov ecx, edi","ret")
  check(live(code,1,setOf("rdi"))==setOf(NativeValueFlow.Location.Register("rdi")))
  check(live(code,1,emptySet())==setOf(NativeValueFlow.Location.Register("rdi")))
  val overwritten=flow("mov edi, 1","nop","call rbx","mov edi, 0","mov ecx, edi","ret")
  check(live(overwritten,1,emptySet())==emptySet<NativeValueFlow.Location>())
 }
 @Test fun anIndirectTargetIsReadEvenWithoutJavaArguments() {
  check(live(flow("mov edi, 1","call rdi","ret"),1,emptySet())==setOf(NativeValueFlow.Location.Register("rdi")))
 }
}
