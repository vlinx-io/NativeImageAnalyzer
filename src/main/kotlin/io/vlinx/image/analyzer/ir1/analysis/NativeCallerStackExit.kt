package io.vlinx.image.analyzer.ir1.analysis

/** The no-callee-saved-register unwind receives the caller stack pointer;
 * a local below that pointer is outside its stack-input range. */
internal object NativeCallerStackExit {
 fun excludes(flow:NativeValueFlow,at:Long,slot:NativeValueFlow.Location.Stack,unwind:(Long)->Boolean):Boolean {
  val i=flow.instructions[at]?:return false
  if(i.op!="lea" || i.args[0]!="rsi")return false
  val memory=NativeValueFlow.memory(i.args[1])?:return false
  if(memory.base!="rsp" || memory.index!=null)return false
  val caller=NativeStackFrame(flow).address(at,i.args[1])?:return false
  // The AMD64 caller SP is beyond the 8-byte return-address slot.
  if(caller!=8L || slot.offset>=0L || slot.offset+slot.bytes>0L || slot.bytes<=0)return false
  var next=flow.instructions[i.address+i.size]?:return false
  val seen=hashSetOf<Long>()
  fun exceptionCopy(i:NativeValueFlow.Instruction)=i.op=="mov" && i.args.size==2 && i.args[0]=="rdi" &&
      NativeValueFlow.register(i.args[1])!=null && NativeScalarEntry.width(i.args[1])==8 && i.args[1] !in setOf("rsp","rsi")
  while(next.op=="nop" || exceptionCopy(next)) {
   if(!seen.add(next.address))return false
   next=flow.instructions[next.address+next.size]?:return false
  }
  if(next.op!="call" || next.address !in flow.terminatingCalls || flow.exceptionTargets[next.address].orEmpty().isNotEmpty())return false
  val target=NativeValueFlow.number(next.args[0])?:return false
  return unwind(target)
 }
}
