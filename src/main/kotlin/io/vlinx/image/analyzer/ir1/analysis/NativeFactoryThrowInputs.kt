package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** Source-argument ABI of a compiler throw factory, corroborated by its real hub and constructor frames. */
internal object NativeFactoryThrowInputs {
    fun prove(binary:BinaryFile,address:Long):Set<String>? {
        val mapping=binary.svmMapping()
        if(mapping.getMethodInfo(address)?.className!="com.oracle.svm.core.code.FactoryThrowMethodHolder")return null
        val flow=NativeStaticInitialization.graph(binary,address)?:return null
        val unwinds=flow.instructions.values.filter { it.op=="call" && NativeValueFlow.number(it.args[0])?.let(mapping::getMethodName)?.substringBefore('(')=="com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters" }
        if(unwinds.isEmpty() || flow.instructions.values.any{it.op=="ret"})return null
        val types=NativeAllocationTypes.forFlow(binary,flow)
        val type=unwinds.map{types.typeAt(it.address,NativeValueFlow.Location.Register("rdi"))?:return null}.distinct().singleOrNull()?:return null
        val klass=runCatching{Class.forName(type,false,null)}.getOrNull()?:return null
        if(!Throwable::class.java.isAssignableFrom(klass))return null
        val ranges=mutableListOf(address to mapping.getNextMethodAddr(address))
        for(i in flow.instructions.values.filter{it.op=="call"}) {
            val target=NativeValueFlow.number(i.args[0])?:return null
            val info=mapping.getMethodInfo(target)
            if(info?.className==type && info.methodName=="<init>")ranges.add(target to mapping.getNextMethodAddr(target))
        }
        val lines=ranges.flatMap{mapping.ipEntriesInRange(it.first,it.second)}
            .flatMap{mapping.getInlineStack(it.absoluteAddress).orEmpty()}.filter{it.className==type && it.methodName=="<init>" && it.sourceLineNumber>0}.map{it.sourceLineNumber}.toSet()
        if(lines.isEmpty())return null
        val shape=PlatformMethodLines.methods(type).filter{it.name=="<init>" && it.lines.containsAll(lines)}.singleOrNull()?:return null
        val gp=listOf("rdi","rsi","rdx","rcx","r8","r9");val inputs=linkedSetOf<String>();var general=0;var floating=0;var at=1
        while(shape.descriptor[at]!=')') {
            val first=shape.descriptor[at]
            while(shape.descriptor[at]=='[')at++
            at=if(shape.descriptor[at]=='L')shape.descriptor.indexOf(';',at)+1 else at+1
            if(first in setOf('D','F')) { if(floating>=8)return null;inputs.add("xmm${floating++}") }
            else { if(general>=gp.size)return null;inputs.add(gp[general++]) }
        }
        return inputs
    }
}
