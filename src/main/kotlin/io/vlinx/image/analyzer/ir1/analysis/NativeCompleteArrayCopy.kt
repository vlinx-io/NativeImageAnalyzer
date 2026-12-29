package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Evidence for an inlined defensive reference-array copy. This does not emit
 * Java until its result bindings and all continuing-edge live values are known. */
internal object NativeCompleteArrayCopy {
    data class Result(val fieldLoad: Long, val ownerOperand: String, val ownerType: String, val getter: String,
                      val copy: NativeForwardArrayCopy.Copy, val target: NativeValueFlow.Pointer,
                      val length: NativeScalarFlow.Value, val commits: Set<Long>)
    fun prove(binary: BinaryFile, flow: NativeValueFlow, head: Long): Result? {
        val copy=NativeForwardArrayCopy.prove(flow,head) ?: return null
        if (copy.elementBytes != 4) return null
        val scalar=NativeScalarFlow(flow)
        fun definition(before:Long, operand:String):NativeValueFlow.Instruction? =
            scalar.wordDefinitions(before,operand)?.singleOrNull()?.address?.let(flow.instructions::get)
        fun dataBase(operand:String):Pair<Long,String>? {
            val lea=definition(head,operand) ?: return null
            if (lea.op != "lea" || NativeScalarEntry.width(lea.args.first()) != 8) return null
            val mem=NativeValueFlow.memory(lea.args.last()) ?: return null
            if (mem.index != null || mem.offset != 8L) return null
            return lea.address to mem.base
        }
        val (sourceAt,sourceOperand)=dataBase(copy.sourceBase) ?: return null
        val decoded=definition(sourceAt,sourceOperand) ?: return null
        if (decoded.op != "lea") return null
        val decode=NativeValueFlow.memory(decoded.args.last()) ?: return null
        if (decode.base != "r14" || decode.index == null || decode.scale != 8 || decode.offset != 0L) return null
        val fieldValue=scalar.value(decoded.address,decode.index) ?: return null
        if (fieldValue.offset != 0 || fieldValue.atom == null || fieldValue.atom.alternatives.isNotEmpty()) return null
        val field=flow.instructions[fieldValue.atom.address] ?: return null
        if (field.op != "mov") return null
        val slot=NativeValueFlow.memory(field.args.last()) ?: return null
        if (slot.index != null || slot.bytes != 4) return null
        val types=NativeAllocationTypes.forFlow(binary,flow)
        val ownerType=types.typeAt(field.address,NativeValueFlow.Location.Register(slot.base)) ?: return null
        val getter=NativeResourceArrayLayout.getters(binary,ownerType)[slot.offset] ?: return null
        val contract=io.vlinx.image.analyzer.codegen.PlatformArrayGetter.contracts(ownerType).singleOrNull { it.getter==getter } ?: return null
        val bound=scalar.value(head,copy.limitOperand) ?: return null
        if (bound.atom == null || bound.atom.alternatives.isNotEmpty() || bound.offset != (if(copy.inclusive) -1 else 0)) return null
        val length=bound.copy(offset=0)
        val lengthLoad=flow.instructions[bound.atom.address] ?: return null
        if(lengthLoad.op != "mov") return null
        val lengthMemory=NativeValueFlow.memory(lengthLoad.args.last()) ?: return null
        if(lengthMemory.base != "r14" || lengthMemory.index == null || lengthMemory.scale != 8 || lengthMemory.offset != 4L || lengthMemory.bytes != 4 ||
            scalar.value(lengthLoad.address,lengthMemory.index) != fieldValue) return null
        val (targetAt,targetOperand)=dataBase(copy.targetBase) ?: return null
        val targetLocation=NativeValueFlow.Location.Register(targetOperand)
        val target=flow.pointer(targetAt,targetLocation) ?: return null
        if(types.typeAt(targetAt,targetLocation)?.replace('.','/') != contract.field.descriptor) return null
        val commits=NativeDynamicArrayExtent.commits(flow,target,length,copy.elementBytes) ?: return null
        val headerWrites=linkedSetOf<Long>(); val lengthWrites=linkedSetOf<Long>(); val calls=linkedSetOf<Long>()
        for(origin in target.origins) when(origin) {
            is NativeValueFlow.Origin.ThreadLocalLoad -> {
                val local=target.copy(origins=setOf(origin))
                val headers=flow.instructions.values.filter { i ->
                    val m=i.args.firstOrNull()?.let(NativeValueFlow::memory)
                    i.op=="mov" && m?.offset==0L && m.index==null && m.bytes==4 && flow.pointer(i.address,NativeValueFlow.Location.Register(m.base))==local
                }
                val header=headers.singleOrNull() ?: return null
                var at=header.address+header.size
                while(flow.instructions[at]?.op=="nop") at+=flow.instructions.getValue(at).size
                val store=flow.instructions[at] ?: return null
                val m=NativeValueFlow.memory(store.args.first()) ?: return null
                if(store.op!="mov" || m.offset!=4L || m.index!=null || m.bytes!=4 ||
                    flow.pointer(at,NativeValueFlow.Location.Register(m.base))!=local || scalar.value(at,store.args.last())!=length) return null
                headerWrites.add(header.address);lengthWrites.add(at)
            }
            is NativeValueFlow.Origin.Call -> {
                if(!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(origin.target?.let(binary.svmMapping()::getMethodName)?.substringBefore('(')) || scalar.value(origin.address,"esi")!=length) return null
                calls.add(origin.address)
            }
            else -> return null
        }
        val load=flow.instructions.getValue(head)
        var elementStore=load.address+load.size
        while(flow.instructions[elementStore]?.op=="nop") elementStore+=flow.instructions.getValue(elementStore).size
        val allowedWrites=headerWrites+lengthWrites+commits+elementStore
        val region=flow.region(setOf(field.address),copy.end)
        for(at in region) {
            if(at==copy.end) continue
            val i=flow.instructions.getValue(at)
            if(i.op=="call" && at !in calls && at !in flow.terminatingCalls) return null
            val m=i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if(m!=null && i.op !in setOf("cmp","test","nop","prefetchnta") && NativeValueFlow.stack(i.args.first())==null && at !in allowedWrites) return null
        }
        if (!NativeCopyControl.prove(flow,field.address,copy,length) { it in flow.terminatingCalls }) return null
        return Result(field.address,slot.base,ownerType,getter,copy,target,length,commits)
    }
}
