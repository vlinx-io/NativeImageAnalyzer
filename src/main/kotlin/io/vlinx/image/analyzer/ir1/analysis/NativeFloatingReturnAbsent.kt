package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** With an explicit non-floating entry ABI, all normally returning paths avoiding
 * any XMM0 producer exclude a managed floating return. Unknown calls and FP
 * instructions do not establish such a path. */
internal object NativeFloatingReturnAbsent {
 fun prove(method:Method):Boolean {
  if(!method.explicitNativeParameters || method.nativeReturnType in setOf("float","double") ||
      method.entryParameterTypes.values.any{it in setOf("float","double")})return false
  val flow=NativeStaticInitialization.graph(method)?:return false
  val binary=method.binaryFile
  return undefinedAtEveryReturn(flow) { i ->
   val target=NativeValueFlow.number(i.args[0])?:return@undefinedAtEveryReturn NativeVirtualDispatch.nonFloating(method,flow,i.address)
   val info=binary.svmMapping().getMethodInfo(target)?:return@undefinedAtEveryReturn false
   val inputs=NativeCallInputs.registers(method,target)?:return@undefinedAtEveryReturn false
   if("xmm0" in inputs)return@undefinedAtEveryReturn false
   // The known ImplicitExceptions create contracts return Throwable references.
   if(info.className=="com.oracle.svm.core.snippets.ImplicitExceptions" && info.methodName.startsWith("create"))return@undefinedAtEveryReturn true
   if(io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(info.qualifiedName) || NativeTailSafepoint.isPreservingStub(info.qualifiedName))true
   else PlatformMethodLines.methods(info.className).filter{it.name==info.methodName}.let{shapes->
    shapes.isNotEmpty() && shapes.none{it.descriptor.substringAfter(')') in setOf("D","F")}
   }
  }
 }
 /** Entry XMM0 has no Java value; the caller establishes that precondition. */
 fun undefinedAtEveryReturn(flow:NativeValueFlow,nonFloatingCall:(NativeValueFlow.Instruction)->Boolean):Boolean {
  val forward=flow.region(setOf(flow.instructions.keys.minOrNull()?:return false),Long.MAX_VALUE)
  val returns=flow.instructions.values.filter{it.op=="ret" && it.address in forward}.map{it.address}
  if(returns.isEmpty())return false
  val normal=hashSetOf<Long>();val todo=ArrayDeque(returns)
  while(todo.isNotEmpty()) { val at=todo.removeLast();if(normal.add(at))todo.addAll(flow.predecessors[at].orEmpty()) }
  for(at in normal.intersect(forward)) {
   val i=flow.instructions.getValue(at)
   if(i.op=="call") {
    if(at !in flow.terminatingCalls && !nonFloatingCall(i))return false
   } else {
    val effects=InsnWriteEffects.of(i.mnemonic,i.operands,false)?:return false
    if("xmm0" in effects.reads || "xmm0" in effects.writes)return false
   }
  }
  return true
 }
}
