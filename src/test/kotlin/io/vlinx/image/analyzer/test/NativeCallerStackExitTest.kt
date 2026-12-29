package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
class NativeCallerStackExitTest {
 private fun flow(code:List<String>,terminal:Boolean=true,handler:Boolean=false):NativeValueFlow {
  val call=code.indexOfFirst{it.startsWith("call ")}.toLong()
  return NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))},
   terminatingCalls=if(terminal)setOf(call) else emptySet(),exceptionTargets=if(handler)mapOf(call to setOf(3L)) else emptyMap())!!
 }
 @Test fun theCallerPointerExcludesOnlyPrivateLocals() {
  val code=listOf("sub rsp, 72","lea rsi, [rsp + 80]","call 100","ret")
  val slot=NativeValueFlow.Location.Stack(-16,8)
  check(NativeCallerStackExit.excludes(flow(code),1,slot){it==100L})
  check(!NativeCallerStackExit.excludes(flow(code),1,slot){false})
  check(!NativeCallerStackExit.excludes(flow(code,false),1,slot){true})
  check(!NativeCallerStackExit.excludes(flow(code,true,true),1,slot){true})
  for(offset in listOf(0L,Long.MAX_VALUE))check(!NativeCallerStackExit.excludes(flow(code),1,NativeValueFlow.Location.Stack(offset,8)){true})
  check(!NativeCallerStackExit.excludes(flow(code.toMutableList().also{it[1]="lea rsi, [rsp + 72]"}),1,slot){true})
  check(!NativeCallerStackExit.excludes(flow(code.toMutableList().also{it[1]="lea rdi, [rsp + 80]"}),1,slot){true})
 }
 @Test fun exceptionRegisterCopiesDoNotAuthorizeInterveningMemoryReads() {
  val slot=NativeValueFlow.Location.Stack(-16,8)
  check(NativeCallerStackExit.excludes(flow(listOf("sub rsp, 72","lea rsi, [rsp + 80]","mov rdi, rax","call 100")),1,slot){true})
  check(!NativeCallerStackExit.excludes(flow(listOf("sub rsp, 72","lea rsi, [rsp + 80]","mov eax, dword ptr [rsp + 64]","call 100")),1,slot){true})
 }
}
