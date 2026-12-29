package io.vlinx.image.analyzer.ir1.analysis

/** Modulo-int register/stack transfers across a single-entry native region.
 * The entry is a symbolic boundary, so loop phis are never compared by merely
 * sharing a set of reaching definitions. Heap/frame alias safety and observable
 * effects must be established separately before replacing the region. */
internal object NativeRegionIntTransfer {
    private data class State(val before: Long, val location: NativeValueFlow.Location, val delta: Int)
    fun delta(flow: NativeValueFlow, start: Long, end: Long, operand: String): Int? {
        val target=NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return null
        val width=if(target is NativeValueFlow.Location.Stack)target.bytes else NativeScalarEntry.width(operand)
        if(width!=4 || start==end)return null
        val region=flow.region(setOf(start),end)-end
        if(start !in flow.instructions || end !in flow.instructions ||
            flow.predecessors[end].orEmpty().none{it in region} ||
            flow.predecessors[start].orEmpty().any{it in region} ||
            region.any{it!=start && flow.predecessors[it].orEmpty().any{p->p !in region}})return null
        val frame=NativeStackFrame(flow)
        val base=frame.address(start,"[rsp]") ?: return null
        if(region.any{frame.address(it,"[rsp]")!=base})return null
        val todo=ArrayDeque<State>();todo.add(State(end,target,0))
        val seen=hashMapOf<Pair<Long,NativeValueFlow.Location>,Int>()
        var result:Int?=null
        fun location(op:String)=NativeValueFlow.register(op) ?: NativeValueFlow.stack(op)
        while(todo.isNotEmpty()) {
            val state=todo.removeLast()
            if(state.before==start) {
                if(state.location!=target) {
                    val input=when(val loc=state.location) {
                        is NativeValueFlow.Location.Stack -> "dword ptr [rsp + ${loc.offset}]"
                        is NativeValueFlow.Location.Register -> if(loc.name.matches(Regex("r[89]|r1[0-5]")))loc.name+"d" else "e"+loc.name.drop(1)
                    }
                    val origin=NativeScalarEntry.origin(flow,start,operand,4) ?: return null
                    if(NativeScalarEntry.origin(flow,start,input,4)!=origin)return null
                }
                if(result!=null && result!=state.delta)return null
                result=state.delta;continue
            }
            val key=state.before to state.location
            val old=seen.putIfAbsent(key,state.delta)
            if(old!=null) { if(old!=state.delta)return null;continue }
            val predecessors=flow.predecessors[state.before].orEmpty().filter{it in region}
            if(predecessors.isEmpty())return null
            for(at in predecessors) {
                val i=flow.instructions[at] ?: return null
                val effects=InsnWriteEffects.of(i.mnemonic,i.operands,false) ?: return null
                var source=state.location;var offset=state.delta
                if(i.op=="call") {
                    if(source is NativeValueFlow.Location.Register && (source.name !in flow.preservedCalls[at].orEmpty() || state.before in flow.exceptionTargets[at].orEmpty()))return null
                } else if(i.op !in setOf("nop","cmp","test") && !i.op.startsWith("j")) {
                    val destination=i.args.firstOrNull()?.let(::location)
                    if(source is NativeValueFlow.Location.Stack) {
                        val write=destination as? NativeValueFlow.Location.Stack
                        if(write!=null && write.offset<source.offset+source.bytes && source.offset<write.offset+write.bytes && write!=source)return null
                    }
                    val writes=destination==source || source is NativeValueFlow.Location.Register && source.name in effects.writes
                    if(writes) {
                        if(destination!=source)return null
                        val width=if(source is NativeValueFlow.Location.Register)NativeScalarEntry.width(i.args[0]) else (source as NativeValueFlow.Location.Stack).bytes
                        if(width !in setOf(4,8))return null
                        when(i.op) {
                            "mov" -> {
                                source=location(i.args.last()) ?: return null
                                if(source is NativeValueFlow.Location.Register && NativeScalarEntry.width(i.args.last()) !in setOf(4,8))return null
                                if(source is NativeValueFlow.Location.Stack && source.bytes !in setOf(4,8))return null
                            }
                            "inc" -> offset+=1
                            "dec" -> offset-=1
                            "lock add" -> if(NativeValueFlow.number(i.args.last())!=0L)return null
                            "add","sub" -> {
                                val amount=NativeValueFlow.number(i.args.last())?.toInt() ?: return null
                                offset+=if(i.op=="add")amount else -amount
                            }
                            else -> return null
                        }
                    }
                }
                todo.add(State(at,source,offset))
            }
        }
        return result
    }
}
