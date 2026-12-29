package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.BinaryFile

internal object NativeReflectedConstructor {
    data class Assignment(val offset: Long, val type: String, val parameter: Int)
    data class Shape(val owner: String, val parameters: List<String>, val modifiers: Int,
                     val assignments: List<Assignment>, val nativeFields: NativeConstructedFields.Summary)
    fun at(binary: BinaryFile, image: Long): Shape? {
        val reader=NativeReflectiveMember(binary)
        val member=reader.read(image)?.takeIf{it.kind=="java.lang.reflect.Constructor"} ?: return null
        val modifiers=reader.modifiers(image)?.takeIf{it and 7.inv()==0} ?: return null
        val wrapper=binary.svmMapping().getMappedMethods().values.singleOrNull {
            it.qualifiedName=="java.lang.reflect.Constructor.newInstanceWithCaller"
        } ?: return null
        val binding=NativeReflectiveConstructor.at(binary,image,wrapper.address) ?: return null
        val fields=NativeConstructedFields.at(binary,binding.factory)?.takeIf{it.type==member.owner} ?: return null
        fun entry(address:Long):NativeValueFlow? {
            val n=NativeStaticInitialization.graph(binary,address) ?: return null
            return NativeValueFlow.create(n.instructions.values.toList(),entryArguments=true,
                exceptionTargets=n.exceptionTargets,terminatingCalls=n.terminatingCalls,preservedCalls=n.preservedCalls)
        }
        val adapter=entry(binding.adapter) ?: return null
        val calls=adapter.instructions.values.filter{it.op=="call"&&
            NativeScalarEntry.register(adapter,it.address,it.args.first(),8)==binding.targetRegister}
        if(calls.isEmpty())return null
        val before=hashSetOf<Long>();val todo=ArrayDeque<Long>()
        calls.forEach{todo.addAll(adapter.predecessors[it.address].orEmpty())}
        while(todo.isNotEmpty()) { val at=todo.removeLast();if(before.add(at))todo.addAll(adapter.predecessors[at].orEmpty()) }
        if(before.any { at ->
            val i=adapter.instructions.getValue(at);val memory=i.args.firstOrNull()?.let(NativeValueFlow::memory)
            i.op=="call" || memory!=null && i.op !in setOf("cmp","test","nop","lea") &&
                NativeValueFlow.stack(i.args.first())==null
        })return null
        val array=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument(binding.arrayRegister)),NativeValueFlow.Encoding.ADDRESS)
        val payloads=hashMapOf<String,NativeFieldRead.Read?>()
        fun parameter(register:String,reference:Boolean):Int? = calls.map { call ->
            val index=if(reference) {
                val read=NativeNullableFieldRead.reference(adapter,call.address,register,array) ?: return null
                if(read.bytes!=4||read.offset<8||read.offset%4!=0L)return null
                ((read.offset-8)/4).takeIf{it<=Int.MAX_VALUE}?.toInt() ?: return null
            } else NativeBoxedArrayInput.integer(adapter,call.address,register,array,
                {hub -> binary.resolveClassNameFromHubOffset(hub*8)},
                {type -> payloads.getOrPut(type){NativeHeapGetter.field(binary,type,if(type=="java.lang.Character")"charValue" else "intValue",false)}}) ?: return null
            if(index !in member.parameters.indices)return null
            if(reference && member.parameters[index] in setOf("int","long","short","byte","char","boolean","float","double"))return null
            if(!reference && member.parameters[index]!="int")return null
            index
        }.distinct().singleOrNull()
        val factory=entry(binding.factory) ?: return null
        val ret=factory.instructions.values.singleOrNull{it.op=="ret"} ?: return null
        val owner=factory.pointer(ret.address,NativeValueFlow.Location.Register("rax")) ?: return null
        val births=owner.origins.map { when(it) {
            is NativeValueFlow.Origin.Call -> it.address
            is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
            else -> return null
        }}.toSet()
        val assignments=mutableListOf<Assignment>()
        for(offset in fields.fields.sorted()) {
            val reference=fields.referenceArguments[offset]
            if(reference!=null) {
                val index=parameter(reference,true) ?: return null
                assignments.add(Assignment(offset,member.parameters[index],index));continue
            }
            val writes=factory.fieldWritesAt(ret.address,NativeValueFlow.Location.Register("rax"),offset,4,births)
            if(writes.missing.isNotEmpty()||writes.sites.isEmpty())return null
            if(writes.sites.all{NativeValueFlow.number(factory.instructions.getValue(it).args.last())==0L})continue
            val input=writes.sites.map { at ->
                NativeScalarEntry.register(factory,at,factory.instructions.getValue(at).args.last(),4) ?: return null
            }.distinct().singleOrNull() ?: return null
            val index=parameter(input,false) ?: return null
            assignments.add(Assignment(offset,"int",index))
        }
        return Shape(member.owner,member.parameters,modifiers,assignments,fields)
    }
}
