package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import javax.lang.model.SourceVersion

/** A declaration is admitted only from the actual JNI linkage consumed by the
 * wrapper's indirect call. No visibility is inferred from a native entry. */
internal object NativeJniDeclaration {
    fun declaration(method: Method, nativeFlow: NativeValueFlow? = null): String? {
        val binary=method.binaryFile; val mapping=binary.svmMapping()
        val info=mapping.getMappedMethods()[method.addr] ?: return null
        val stacks=mapping.getInlineStacksForRange(method.addr,mapping.getNextMethodAddr(method.addr))
        if(stacks.values.flatten().none { it.className=="com.oracle.svm.core.jni.JNIGeneratedMethodSupport" && it.methodName=="nativeCallAddress" })return null
        fun graph(address:Long):NativeValueFlow? {
            val raw=NativeStaticInitialization.graph(binary,address) ?: return null
            return NativeValueFlow.create(raw.instructions.values.toList(),entryArguments=true,
                exceptionTargets=raw.exceptionTargets,terminatingCalls=raw.terminatingCalls,preservedCalls=raw.preservedCalls)
        }
        val flow=nativeFlow ?: graph(method.addr) ?: return null
        val prefix="com.oracle.svm.core.jni.access.JNINativeLinkage."
        fun name(i:NativeValueFlow.Instruction)=NativeValueFlow.number(i.args.firstOrNull().orEmpty())?.let(mapping::getMethodName)
        val resolve=flow.instructions.values.filter { it.op=="call" && name(it)==prefix+"getOrFindEntryPoint" }.singleOrNull() ?: return null
        val indirect=flow.instructions.values.filter { it.op=="call" && NativeValueFlow.number(it.args.first())==null }.singleOrNull() ?: return null
        val definitions=NativeScalarFlow(flow).wordDefinitions(indirect.address,indirect.args.first()) ?: return null
        if(definitions.size!=1 || definitions.single().address!=resolve.address || definitions.single().location!=NativeValueFlow.Location.Register("rax"))return null
        val pointer=flow.pointer(resolve.address,NativeValueFlow.Location.Register("rdi")) ?: return null
        if(pointer.encoding!=NativeValueFlow.Encoding.ADDRESS)return null
        val image=(pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset ?: return null
        if(binary.heapObjectClassName(image)!=prefix.dropLast(1))return null
        val owner=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")),NativeValueFlow.Encoding.ADDRESS)
        fun slot(getter:String,begin:Long):Long? {
            val entry=mapping.getMappedMethods().values.singleOrNull { it.qualifiedName==prefix+getter } ?: return null
            val body=graph(entry.address) ?: return null
            val calls=body.instructions.values.filter { it.op=="call" && name(it)==prefix+"mangleName" && NativeWordConstant.value(body,it.address,"rsi")==begin }
            val call=calls.singleOrNull() ?: return null
            return NativeNullableFieldRead.reference(body,call.address,"rdi",owner)?.offset
        }
        fun string(offset:Long?):String? = offset?.let { binary.readHeapReference(image,it) }?.let { binary.getInstanceFromHeap(it)?.value as? StringInstanceInfo }?.value
        val className=string(slot("getShortName",1)) ?: return null
        val methodName=string(slot("getShortName",0)) ?: return null
        val descriptor=string(slot("getSignature",1)) ?: return null
        if(className!="L"+info.className.replace('.','/')+";" || methodName!=info.methodName)return null
        if(!SourceVersion.isIdentifier(methodName)||SourceVersion.isKeyword(methodName))return null
        // Only the zero-argument void static ABI is proved here; other JNI
        // signatures require their own parameter and result conversion proofs.
        if(descriptor!="()V" || !NativeEntryUnused.prove(flow,"rdi"))return null
        return "static native void $methodName();"
    }
}
