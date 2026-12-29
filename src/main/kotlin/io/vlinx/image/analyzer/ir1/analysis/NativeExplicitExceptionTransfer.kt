package io.vlinx.image.analyzer.ir1.analysis

/** The returned exception object remains in RAX while jumping to a handler
 * corroborated by native exception metadata. The caller must separately prove
 * that the call constructs an exception; arbitrary ordinary calls do not qualify. */
internal object NativeExplicitExceptionTransfer {
 fun handler(flow:NativeValueFlow,call:Long):Long? {
  val i=flow.instructions[call]?.takeIf{it.op=="call"}?:return null
  val handlers=flow.exceptionTargets.values.flatten().toSet()
  if(handlers.isEmpty())return null
  var at=call+i.size;var jumped=false
  val seen=hashSetOf<Long>()
  while(seen.size<64 && seen.add(at)) {
   if(jumped && at in handlers)return at
   val next=flow.instructions[at]?:return null
   when(next.op) {
    "nop" -> at+=next.size
    "jmp" -> {at=NativeValueFlow.number(next.args.first())?:return null;jumped=true}
    else -> return null
   }
  }
  return null
 }
}
