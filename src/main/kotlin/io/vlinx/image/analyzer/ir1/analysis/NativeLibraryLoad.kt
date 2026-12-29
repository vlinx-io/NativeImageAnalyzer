package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Recover the actual System.loadLibrary contract at a substituted platform
 * loader call. A library name is an input value, never inferred from a sample. */
internal object NativeLibraryLoad {
    fun prepare(method:Method) {
        val binary=method.binaryFile;val mapping=binary.svmMapping()
        val flow=NativeStaticInitialization.graph(method) ?: return
        for(call in flow.instructions.values.filter{it.op=="call"}) {
            val target=NativeValueFlow.number(call.args.first()) ?: continue
            if(mapping.getMethodName(target)?.substringBefore('(')!="com.oracle.svm.core.jdk.NativeLibrarySupport.loadLibraryRelative")continue
            val lines=mapping.getInlineStack(call.address+call.size).orEmpty()
                .filter{it.className=="java.lang.System"&&it.methodName=="loadLibrary"}.map{it.sourceLineNumber}.toSet()
            if(lines.isEmpty()||lines.any { it <= 0 }||PlatformMethodLines.methods("java.lang.System").filter{
                    it.name=="loadLibrary"&&it.isPublic&&it.isStatic
                }.singleOrNull()?.descriptor!="(Ljava/lang/String;)V")continue
            fun image(register:String):Long? {
                val p=flow.pointer(call.address,NativeValueFlow.Location.Register(register)) ?: return null
                if(p.encoding!=NativeValueFlow.Encoding.ADDRESS)return null
                return (p.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset
            }
            val receiver=image("rdi") ?: continue
            if(binary.heapObjectClassName(receiver)!="com.oracle.svm.core.jdk.NativeLibrarySupport")continue
            val library=image("rsi")?.let{binary.getInstanceFromHeap(it)?.value as? StringInstanceInfo} ?: continue
            method.nativeApiCalls[call.address]=NativeApiCall("java.lang.System.loadLibrary","void",listOf("rsi"),call.address+call.size)
                .also{it.constantOperands=mapOf(0 to library)}
        }
    }
}
