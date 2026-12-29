package io.vlinx.image.analyzer.ir1.analysis

/** Explicit overwrite before any use of an incoming general register.
 * Unknown callees and external exits are uses, not implicit kills. */
internal object NativeUnusedRegisterInput {
 fun prove(flow:NativeValueFlow,register:String,tailPreserved:(Long)->Boolean={false}):Boolean {
  return prove(flow,register,{null},tailPreserved)
 }
 fun prove(flow:NativeValueFlow,register:String,callInputs:(Long)->Set<String>?,tailPreserved:(Long)->Boolean):Boolean {
  if(register.startsWith("xmm") || register in setOf("rsp","r14","r15"))return false
  val todo=ArrayDeque<Long>();todo.add(flow.instructions.keys.minOrNull()?:return false)
  val seen=hashSetOf<Long>()
  while(todo.isNotEmpty()) {
   val at=todo.removeLast();if(!seen.add(at))continue
   val i=flow.instructions[at]?:return false
   val e=InsnWriteEffects.of(i.mnemonic,i.operands,false)?:return false
   if(i.op=="nop") {todo.addAll(flow.successors[at].orEmpty());continue}
   if(i.op=="ret") {if(register=="rax")return false;continue}
   if(i.op=="call") {
    val target=NativeValueFlow.number(i.args[0])?:return false
    val inputs=callInputs(target)?:return false
    if(register in inputs)return false
    // Absence from inputs does not prove a clobber; follow later reads too.
    todo.addAll(flow.successors[at].orEmpty());continue
   }
   if(i.op.startsWith("j") && NativeValueFlow.number(i.args[0]) !in flow.instructions) {
    val target=NativeValueFlow.number(i.args[0])?:return false
    if(register=="rax" || !tailPreserved(target))return false
   }
   val zero=i.op in setOf("xor","sub") && i.args.size==2 && i.args[0]==i.args[1] && NativeValueFlow.register(i.args[0])?.name==register && NativeScalarEntry.width(i.args[0]) in setOf(4,8)
   if(zero)continue
   val overwrite=i.op in setOf("mov","movabs","movzx","movsx","movsxd","lea") && NativeValueFlow.register(i.args[0])?.name==register && NativeScalarEntry.width(i.args[0]) in setOf(4,8)
   if(register in e.reads || !overwrite && register in e.writes)return false
   if(overwrite)continue
   todo.addAll(flow.successors[at].orEmpty())
  }
  return true
 }
}
