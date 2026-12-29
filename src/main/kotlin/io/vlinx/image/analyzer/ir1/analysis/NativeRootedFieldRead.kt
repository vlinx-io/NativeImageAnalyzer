package io.vlinx.image.analyzer.ir1.analysis

/** Read a scalar either from this object or its non-null canonical root.
 * The two loads must read the same slot and be separated by the root null test. */
internal object NativeRootedFieldRead {
    data class Read(val offset: Long, val bytes: Int, val rootOffset: Long)
    fun scalar(flow: NativeValueFlow, before: Long, operand: String,
               owner: NativeValueFlow.Pointer): Read? {
        val scalar=NativeScalarFlow(flow).value(before,operand) ?: return null
        if(scalar.offset!=0)return null
        val atom=scalar.atom ?: return null
        val roots=atom.alternatives.ifEmpty { setOf(NativeScalarFlow.Definition(atom.address,atom.location)) }
        if(roots.size!=2)return null
        data class Load(val at:Long,val field:NativeValueFlow.Memory,val root:NativeFieldRead.Read?)
        val loads=roots.map { definition ->
            val i=flow.instructions[definition.address] ?: return null
            if(i.op!="mov"||NativeScalarEntry.width(i.args.first())!=4)return null
            val field=NativeValueFlow.memory(i.args.last()) ?: return null
            if(field.bytes!=4||field.offset<0)return null
            if(field.index==null&&flow.pointer(i.address,NativeValueFlow.Location.Register(field.base))==owner)
                Load(i.address,field,null)
            else {
                if(field.base!="r14"||field.index==null||field.scale!=8)return null
                val root=NativeFieldRead.scalar(flow,i.address,field.index,owner)?.takeIf { it.bytes==4 } ?: return null
                Load(i.address,field,root)
            }
        }
        val direct=loads.singleOrNull{it.root==null} ?: return null
        val rooted=loads.singleOrNull{it.root!=null} ?: return null
        if(direct.field.offset!=rooted.field.offset)return null
        val guards=flow.instructions.values.filter { branch ->
            if(branch.op !in setOf("je","jz","jne","jnz"))return@filter false
            val test=flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get) ?: return@filter false
            if(test.op!="test"||test.args.size!=2||test.args[0]!=test.args[1])return@filter false
            if(NativeFieldRead.scalar(flow,test.address,test.args[0],owner)!=rooted.root)return@filter false
            val target=NativeValueFlow.number(branch.args.first()) ?: return@filter false
            val equal=branch.op in setOf("je","jz")
            val onNull=if(equal)target else branch.address+branch.size
            val onValue=if(equal)branch.address+branch.size else target
            val nullReach=flow.region(setOf(onNull),before)
            val valueReach=flow.region(setOf(onValue),before)
            direct.at in nullReach && rooted.at !in nullReach && rooted.at in valueReach && direct.at !in valueReach &&
                // Every path from entry to either load must pass the null test.
                direct.at !in flow.region(setOf(flow.instructions.keys.minOrNull()!!),branch.address) &&
                rooted.at !in flow.region(setOf(flow.instructions.keys.minOrNull()!!),branch.address)
        }
        if(guards.size!=1)return null
        return Read(direct.field.offset,4,rooted.root!!.offset)
    }
}
