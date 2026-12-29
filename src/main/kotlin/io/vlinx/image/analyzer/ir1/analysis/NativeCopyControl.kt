package io.vlinx.image.analyzer.ir1.analysis

/** The zero-length path bypasses the copy, and no extra normal cycle or exit is
 * hidden in the allocation/control region being replaced. */
internal object NativeCopyControl {
    fun prove(flow:NativeValueFlow,start:Long,copy:NativeForwardArrayCopy.Copy,length:NativeScalarFlow.Value,
              failure:(Long)->Boolean):Boolean {
        val scalar=NativeScalarFlow(flow)
        val previous=flow.predecessors[copy.end].orEmpty()
        val latch=previous.singleOrNull { at -> flow.instructions[at]?.let {
            it.op in setOf("jl","jle") && NativeValueFlow.number(it.args.first())==copy.start
        }==true } ?: return false
        val zero=(previous-latch).singleOrNull()?.let(flow.instructions::get) ?: return false
        if(zero.op !in setOf("je","jz") || NativeValueFlow.number(zero.args.first())!=copy.end)return false
        val test=flow.predecessors[zero.address]?.singleOrNull()?.let(flow.instructions::get) ?: return false
        val operand=when {
            test.op=="test" && test.args[0]==test.args[1] -> test.args[0]
            test.op=="cmp" && NativeValueFlow.number(test.args.last())==0L -> test.args[0]
            else -> return false
        }
        if(scalar.value(test.address,operand)!=length)return false
        val colors=HashMap<Pair<Long,Boolean>,Int>();var reached=false
        fun visit(at:Long, guarded:Boolean):Boolean {
            if(at==copy.end) {reached=true;return true}
            if(at==copy.start && !guarded)return false
            val key=at to guarded
            if(colors[key]==1)return false
            if(colors[key]==2)return true
            if(at !in flow.instructions)return false
            if(flow.exceptionTargets[at].orEmpty().isNotEmpty())return false
            if(failure(at))return true
            colors[key]=1
            val edges=if(at==copy.start)setOf(copy.end) else flow.successors[at].orEmpty()
            if(edges.isEmpty()||!edges.all { visit(it,guarded || (at==zero.address && it!=copy.end)) })return false
            colors[key]=2;return true
        }
        return visit(start,false)&&reached
    }
}
