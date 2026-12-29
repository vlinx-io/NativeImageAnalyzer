package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** A fully inlined bootstrap cause constructor. The caught/fresh cause is an
 * explicit input; both its message and its identity must reach the new object. */
internal object NativeInlineThrowableCause {
    data class Binding(val start:Long,val unwind:Long,val type:String,val receiver:NativeValueFlow.Pointer,
                       val cause:NativeValueFlow.Pointer,val concat:Long)
    fun at(method:Method,flow:NativeValueFlow,start:Long,unwind:Long,
           cause:NativeValueFlow.Pointer,causeType:String):Binding? {
        val binary=method.binaryFile;val mapping=binary.svmMapping()
        fun name(at:Long)=flow.instructions[at]?.takeIf{it.op=="call"}?.args?.firstOrNull()?.let(NativeValueFlow::number)
            ?.let(mapping::getMethodName)
        if(name(unwind)?.substringBefore('(')!="com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters")return null
        val receiver=flow.pointer(unwind,NativeValueFlow.Location.Register("rdi")) ?: return null
        val extent=NativeAllocationExtent.prove(flow,receiver) ?: return null
        val type=NativeAllocationTypes.forFlow(binary,flow).typeAt(unwind,NativeValueFlow.Location.Register("rdi")) ?: return null
        val klass=runCatching{Class.forName(type,false,null)}.getOrNull() ?: return null
        val sourceClass=runCatching{Class.forName(causeType,false,null)}.getOrNull() ?: return null
        if(!Throwable::class.java.isAssignableFrom(klass)||!Throwable::class.java.isAssignableFrom(sourceClass)||
            sourceClass.getMethod("toString").declaringClass!=Throwable::class.java||
            sourceClass.getMethod("getLocalizedMessage").declaringClass!=Throwable::class.java||
            sourceClass.getMethod("getMessage").declaringClass!=Throwable::class.java)return null
        val region=flow.region(setOf(start),unwind)
        val frames=(region+unwind).flatMap{at -> val i=flow.instructions[at] ?: return@flatMap emptyList()
            if(i.op!="call")emptyList() else mapping.getInlineStack(at+i.size).orEmpty()}
        var parent:Class<*>?=klass
        while(parent!=null&&parent!=Any::class.java) {
            val lines=frames.filter{it.className==parent!!.name&&it.methodName=="<init>"}.map{it.sourceLineNumber}.filter{it>0}.toSet()
            if(lines.isEmpty()||PlatformMethodLines.methods(parent.name).filter{it.name=="<init>"&&it.lines.containsAll(lines)}
                .singleOrNull()?.descriptor!="(Ljava/lang/Throwable;)V")return null
            parent=parent.superclass
        }
        val causeSlot=NativeThrowableFactory.causeSlot(binary) ?: return null
        val message=NativeHeapGetter.field(binary,"java.lang.Throwable","getMessage",true)?.takeIf{it.bytes==4} ?: return null
        if(listOf(causeSlot,message.offset).any{it<0||it+4>extent.bytes})return null
        val births=receiver.origins.map{when(it){is NativeValueFlow.Origin.Call->it.address
            is NativeValueFlow.Origin.ThreadLocalLoad->it.address;else->return null}}.toSet()
        fun writes(offset:Long):Set<Long>? {
            val w=flow.fieldWrites(unwind,receiver,offset,4,births)
            return w.sites.takeIf{it.isNotEmpty()&&w.missing.isEmpty()}
        }
        val causes=writes(causeSlot) ?: return null
        if(causes.any{at -> val i=flow.instructions.getValue(at);val source=NativeValueFlow.register(i.args.last()) ?: return null
            flow.pointer(at,source)!=cause.copy(encoding=NativeValueFlow.Encoding.COMPRESSED_REFERENCE)})return null
        fun string(at:Long,operand:String):String? {
            val immediate=NativeValueFlow.number(operand)
            val offset=if(immediate!=null)immediate.takeIf{it in 1..0xffffffffL}?.times(8) else {
                val location=NativeValueFlow.register(operand) ?: return null
                val p=flow.pointer(at,location) ?: return null
                if(p.encoding!=NativeValueFlow.Encoding.ADDRESS)return null
                (p.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset
            } ?: return null
            return (binary.getInstanceFromHeap(offset)?.value as? StringInstanceInfo)?.value
        }
        val calls=linkedSetOf<Long>()
        for(at in writes(message.offset) ?: return null) {
            val value=NativeScalarFlow(flow).value(at,flow.instructions.getValue(at).args.last()) ?: return null
            if(value.offset!=0)return null
            val atom=value.atom ?: return null
            val roots=atom.alternatives.ifEmpty{setOf(NativeScalarFlow.Definition(atom.address,atom.location))}
            if(roots.size!=2)return null
            val literal=roots.singleOrNull{r -> val i=flow.instructions.getValue(r.address)
                i.op=="mov"&&string(i.address,i.args.last())==causeType} ?: return null
            val other=roots.single{it!=literal};val compressed=flow.instructions.getValue(other.address)
            if(compressed.op!="shr"||NativeValueFlow.number(compressed.args.last())!=3L)return null
            val pointer=flow.pointer(compressed.address+compressed.size,other.location) ?: return null
            if(pointer.encoding!=NativeValueFlow.Encoding.COMPRESSED_REFERENCE)return null
            val call=(pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Call)?.address ?: return null
            if(name(call)!="com.oracle.svm.enterprise.core.sboutlining.c.String(AAA)"||
                string(call,"rdi")!=causeType||string(call,"rsi")!=": "||
                NativeFieldRead.reference(flow,call,"rdx",cause)!=message)return null
            val lines=mapping.getInlineStack(call+flow.instructions.getValue(call).size).orEmpty()
                .filter{it.className=="java.lang.Throwable"&&it.methodName=="toString"}.map{it.sourceLineNumber}.toSet()
            if(lines.isEmpty()||PlatformMethodLines.methods("java.lang.Throwable").filter{it.name=="toString"&&it.lines.containsAll(lines)}.singleOrNull()
                ?.descriptor!="()Ljava/lang/String;")return null
            val guards=region.filter { g ->
                val branch=flow.instructions[g] ?: return@filter false
                if(branch.op !in setOf("je","jz","jne","jnz"))return@filter false
                val test=flow.predecessors[g]?.singleOrNull()?.let(flow.instructions::get) ?: return@filter false
                if(test.op!="test"||test.args.size!=2||test.args[0]!=test.args[1]||
                    NativeFieldRead.scalar(flow,test.address,test.args[0],cause)!=message)return@filter false
                val target=NativeValueFlow.number(branch.args.first()) ?: return@filter false
                val equal=branch.op in setOf("je","jz")
                val zero=flow.region(setOf(if(equal)target else g+branch.size),at)
                val nonzero=flow.region(setOf(if(equal)g+branch.size else target),at)
                val bypass=flow.region(setOf(start),g)
                literal.address in zero&&call !in zero&&call in nonzero&&literal.address !in nonzero&&
                    literal.address !in bypass&&call !in bypass
            }
            if(guards.size!=1)return null
            calls.add(call)
        }
        val concat=calls.singleOrNull() ?: return null
        if(!NativePrivateConstruction.prove(flow,start,unwind,listOf(receiver),{at ->
            when(name(at)?.substringBefore('(')) {
                "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
                "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance" ->
                    receiver.origins.any{it is NativeValueFlow.Origin.Call&&it.address==at}
                "java.lang.Throwable.fillInStackTrace" -> flow.pointer(at,NativeValueFlow.Location.Register("rdi"))==receiver
                else -> at==concat
            }
        }))return null
        return Binding(start,unwind,type,receiver,cause,concat)
    }
}
