package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test
class NativeFloatingReturnAbsentTest {
 private fun flow(vararg code:String)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
 @Test fun everyNormallyReturningPathMustExcludeFloatingProduction() {
  check(NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow("ret")){false})
  for(i in listOf("movsd xmm0, qword ptr [rdi]","pxor xmm0, xmm0","ucomisd xmm0, xmm1"))check(!NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow(i,"ret")){true})
  check(!NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow("test edi, edi","je 4","movsd xmm0, qword ptr [rdi]","ret","ret")){false})
 }
 @Test fun anUnknownCalleeOrMissingReturnCannotEstablishTheProof() {
  check(!NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow("call 100","ret")){false})
  check(NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow("call 100","ret")){true})
  check(!NativeFloatingReturnAbsent.undefinedAtEveryReturn(flow("jmp 0")){true})
 }
}
