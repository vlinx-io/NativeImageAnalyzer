package io.vlinx.image.analyzer.test
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.Test

class NativeExplicitExceptionTransferTest {
 private fun flow(vararg middle:String):NativeValueFlow {
  val code=listOf("call 100","call 200",*middle,"ret","ret","ret")
  return NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))},exceptionTargets=mapOf(0L to setOf(6L)))!!
 }
 @Test fun anUnmodifiedExceptionCanJumpToAMetadataHandler() {
  check(NativeExplicitExceptionTransfer.handler(flow("nop","jmp 6"),1)==6L)
  val f=flow("nop","jmp 6")
  check(NativeExplicitExceptionTransfer.handler(NativeValueFlow.create(f.instructions.values.toList())!!,1)==null)
 }
 @Test fun valueChangesAndUnprovedTransfersAreRejected() {
  for(middle in listOf(arrayOf("mov eax, 0","jmp 6"),arrayOf("nop","je 6"),arrayOf("nop","jmp 4"),arrayOf("nop","jmp 2"),arrayOf("call 300","jmp 6"))) {
   check(NativeExplicitExceptionTransfer.handler(flow(*middle),1)==null)
  }
 }
}
