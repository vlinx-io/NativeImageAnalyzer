package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformBytecode

/** A native Java vtable dispatch through the hub of its actual receiver. */
internal object NativeVirtualDispatch {
 fun prove(flow:NativeValueFlow,at:Long):Boolean {
  val call=flow.instructions[at]?:return false
  if(call.op!="call")return false
  val target=NativeValueFlow.register(call.args[0])?:return false
  val scalar=NativeScalarFlow(flow)
  val slot=scalar.wordDefinitions(at,target.name)?.singleOrNull()?.let{flow.instructions[it.address]}?:return false
  if(slot.op!="mov" || NativeScalarEntry.width(slot.args[0])!=8)return false
  val table=NativeValueFlow.memory(slot.args[1])?:return false
  if(table.base!="r14" || table.index==null || table.scale!=8 || table.bytes!=8 || table.offset<=0 || table.offset%8!=0L)return false
  val shift=flow.reaching(slot.address,NativeValueFlow.Location.Register(table.index)).singleOrNull()?.let(flow.instructions::get)?:return false
  if(shift.op!="shr" || NativeScalarEntry.width(shift.args[0])!=4 || NativeValueFlow.number(shift.args[1])!=5L)return false
  val load=flow.reaching(shift.address,NativeValueFlow.Location.Register(table.index)).singleOrNull()?.let(flow.instructions::get)?:return false
  if(load.op!="mov" || NativeScalarEntry.width(load.args[0])!=4)return false
  val hub=NativeValueFlow.memory(load.args[1])?:return false
  if(hub.base!="r14" || hub.index==null || hub.scale!=8 || hub.bytes!=4 || hub.offset!=0L)return false
  val receiver=scalar.wordDefinitions(at,"rdi")?.singleOrNull()?.let{flow.instructions[it.address]}?:return false
  if(receiver.op!="lea" || NativeScalarEntry.width(receiver.args[0])!=8)return false
  val decoded=NativeValueFlow.memory(receiver.args[1])?:return false
  return decoded.base=="r14" && decoded.index!=null && decoded.scale==8 && decoded.offset==0L &&
      scalar.sameBits(load.address,hub.index,receiver.address,decoded.index)
 }
 fun nonFloating(method:Method,flow:NativeValueFlow,at:Long):Boolean {
  if(!prove(flow,at))return false
  val i=flow.instructions.getValue(at);val mapping=method.binaryFile.svmMapping()
  if(!mapping.hasIPEntryAt(at+i.size))return false
  val frame=mapping.getInlineStack(at+i.size)?.firstOrNull()?:return false
  val bodies=PlatformBytecode.methods(frame.className).filter{it.name==frame.methodName && frame.sourceLineNumber in it.sourceLines}
  if(bodies.isEmpty())return false
  val calls=bodies.flatMap{it.instructions}.filter{it.opcode in setOf(182,185)}
  if(calls.isEmpty())return false
  return calls.all { instruction ->
   val d=instruction.member?.descriptor?:return@all false
   if(d.substringAfter(')') in setOf("F","D"))return@all false
   var n=1
   while(d[n]!=')') {
    val first=d[n];while(d[n]=='[')n++
    n=if(d[n]=='L')d.indexOf(';',n)+1 else n+1
    if(first in setOf('F','D'))return@all false
   }
   true
  }
 }
 /** Conservative incoming registers for a proved Java dispatch with no stack
  * arguments. The union covers every bootstrap virtual invocation in the
  * corroborated method body; it does not guess a concrete mutable vtable target. */
 fun inputs(method:Method,flow:NativeValueFlow,at:Long):Set<String>? {
  if(!nonFloating(method,flow,at))return null
  val i=flow.instructions.getValue(at)
  val frame=method.binaryFile.svmMapping().getInlineStack(at+i.size)?.firstOrNull()?:return null
  val calls=PlatformBytecode.methods(frame.className).filter{it.name==frame.methodName && frame.sourceLineNumber in it.sourceLines}
      .flatMap{it.instructions}.filter{it.opcode in setOf(182,185)}
  var maximum=1
  for(call in calls) {
   val d=call.member?.descriptor?:return null
   var n=1;var count=1
   while(d[n]!=')') {
    while(d[n]=='[')n++
    n=if(d[n]=='L')d.indexOf(';',n)+1 else n+1
    count++
   }
   if(count>6)return null
   maximum=maxOf(maximum,count)
  }
  return listOf("rdi","rsi","rdx","rcx","r8","r9").take(maximum).toSet()
 }

}
