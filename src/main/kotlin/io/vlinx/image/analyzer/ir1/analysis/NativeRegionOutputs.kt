package io.vlinx.image.analyzer.ir1.analysis

/** Values written by a region which may be read after its normal continuation.
 * Unknown instructions, escaping frame addresses and unproved callee stack
 * inputs fail closed. Native callee frame analysis supplies implicit stack reads. */
internal object NativeRegionOutputs {
    fun live(flow: NativeValueFlow, start: Long, end: Long,
             preserved: (Long) -> Set<String> = { emptySet() },
             callInputs: (Long) -> Set<String>? = { null },
             stackInputs: (Long) -> Set<NativeValueFlow.Location.Stack>?): Set<NativeValueFlow.Location>? =
        live(flow,start,end,preserved,callInputs,{false},stackInputs)

    fun live(flow: NativeValueFlow, start: Long, end: Long,
             preserved: (Long) -> Set<String>,
             callInputs: (Long) -> Set<String>?,
             tailReturn: (Long) -> Boolean,
             stackInputs: (Long) -> Set<NativeValueFlow.Location.Stack>?): Set<NativeValueFlow.Location>? {
        return live(flow,start,end,preserved,callInputs,tailReturn,setOf("rax","xmm0"),stackInputs)
    }

    fun live(flow: NativeValueFlow, start: Long, end: Long,
             preserved: (Long) -> Set<String>,
             callInputs: (Long) -> Set<String>?,
             tailReturn: (Long) -> Boolean,
             returnRegisters: Set<String>,
             stackInputs: (Long) -> Set<NativeValueFlow.Location.Stack>?): Set<NativeValueFlow.Location>? {
        return live(flow,start,end,preserved,callInputs,tailReturn,returnRegisters,{_,_->false},stackInputs)
    }
    fun live(flow: NativeValueFlow, start: Long, end: Long,
             preserved: (Long) -> Set<String>, callInputs: (Long) -> Set<String>?,
             tailReturn: (Long) -> Boolean, returnRegisters: Set<String>,
             terminalFrameExit: (Long,NativeValueFlow.Location.Stack) -> Boolean,
             stackInputs: (Long) -> Set<NativeValueFlow.Location.Stack>?): Set<NativeValueFlow.Location>? {
        return live(flow,start,end,preserved,callInputs,tailReturn,returnRegisters,terminalFrameExit,{null},stackInputs)
    }
    fun live(flow: NativeValueFlow, start: Long, end: Long,
             preserved: (Long) -> Set<String>, callInputs: (Long) -> Set<String>?,
             tailReturn: (Long) -> Boolean, returnRegisters: Set<String>,
             terminalFrameExit: (Long,NativeValueFlow.Location.Stack) -> Boolean,
             registerOnlyIndirectInputs: (Long) -> Set<String>?,
             stackInputs: (Long) -> Set<NativeValueFlow.Location.Stack>?): Set<NativeValueFlow.Location>? {
        val abiInputs=setOf("rdi","rsi","rdx","rcx","r8","r9") + (0..7).map { "xmm$it" }
        val registers=setOf("rax","rbx","rcx","rdx","rsi","rdi","rbp") + (8..13).map { "r$it" } + (0..15).map { "xmm$it" }
        val frame=NativeStackFrame(flow)
        fun frameBase(at:Long)=frame.address(at,"qword ptr [rsp]")
        val endFrame=frameBase(end) ?: return null
        val candidates=linkedSetOf<NativeValueFlow.Location>()
        for(at in flow.region(setOf(start),end)-end) {
            val i=flow.instructions.getValue(at)
            val e=InsnWriteEffects.of(i.mnemonic,i.operands,false) ?: return null
            val writes=if(i.op=="call") {
                if(at in flow.terminatingCalls)emptySet() else {
                    val target=NativeValueFlow.number(i.args.first())
                    if(target==null) { if(registerOnlyIndirectInputs(at)==null)return null; registers } else registers-preserved(target)
                }
            } else e.writes.toSet()
            writes.filter { it !in setOf("rsp","r14","r15") }.mapTo(candidates) { NativeValueFlow.Location.Register(it) }
            val m=i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if(m!=null && i.op !in setOf("cmp","test","nop") && m.base=="rsp") {
                val address=frame.address(at,i.args.first()) ?: return null
                candidates.add(NativeValueFlow.Location.Stack(address,m.bytes))
            }
        }
        fun overlap(a:Long,bytes:Int,b:Long,count:Int)=a<b+count && b<a+bytes
        val live=linkedSetOf<NativeValueFlow.Location>()
        for(location in candidates) {
            val todo=ArrayDeque<Long>();todo.add(end)
            val seen=hashSetOf<Long>();var used=false
            while(todo.isNotEmpty() && !used) {
                val at=todo.removeLast();if(!seen.add(at))continue
                val i=flow.instructions[at] ?: return null
                val effect=InsnWriteEffects.of(i.mnemonic,i.operands,false) ?: return null
                if(location is NativeValueFlow.Location.Stack && (frameBase(at) ?: return null)>=location.offset+location.bytes)continue
                if(i.op.startsWith("j") && NativeValueFlow.number(i.args.first()) !in flow.instructions) {
                    val target=NativeValueFlow.number(i.args.first()) ?: return null
                    if(!tailReturn(target)) return null
                    if(location is NativeValueFlow.Location.Register && location.name in returnRegisters) { used=true;break }
                }
                val callee=if(i.op=="call") NativeValueFlow.number(i.args.first()) else null
                val indirect=if(i.op=="call" && callee==null)registerOnlyIndirectInputs(at) ?: return null else null
                val inputs=indirect ?: callee?.let(callInputs) ?: abiInputs
                if(location is NativeValueFlow.Location.Register) {
                    val zero=i.op in setOf("xor","sub") && i.args.size==2 && i.args[0]==i.args[1] && NativeScalarEntry.width(i.args[0]) in setOf(4,8)
                    val overwrite = i.op in setOf("mov","movabs","movzx","movsx","movsxd","lea") &&
                        NativeScalarEntry.width(i.args.first()) in setOf(4,8)
                    // InsnWriteEffects primarily models kills. Retain a destination
                    // as a possible input unless this instruction proves overwrite.
                    val readsOld = location.name in effect.reads || i.op != "call" && !overwrite && location.name in effect.writes
                    if(!zero && (readsOld || i.op=="call" && location.name in inputs || i.op=="ret" && location.name in returnRegisters)) {used=true;break}
                    if(location.name in effect.writes || callee!=null && location.name !in preserved(callee))continue
                } else if(location is NativeValueFlow.Location.Stack) {
                    var killed=false
                    for((index,operand) in i.args.withIndex()) {
                        val memory=NativeValueFlow.memory(operand) ?: continue
                        val address=frame.address(at,operand)
                        if(memory.base=="rsp" && address==null)return null
                        if(address==null)continue
                        if(i.op=="lea") {
                            if(terminalFrameExit(at,location)) {killed=true;break}
                            return null // an unproved frame pointer can escape
                        }
                        if(memory.bytes<=0)return null
                        if(!overlap(location.offset,location.bytes,address,memory.bytes))continue
                        val write=index==0 && i.op in setOf("mov","movq","movd","movss","movsd")
                        if(!write)used=true
                        else if(address<=location.offset && address+memory.bytes>=location.offset+location.bytes)killed=true
                    }
                    if(used)break
                    if(killed)continue
                    if(i.op=="call") {
                        val target=NativeValueFlow.number(i.args.first())
                        val inputs=if(target==null) { if(indirect==null)return null; emptySet() } else stackInputs(target) ?: return null
                        val base=frameBase(at) ?: return null
                        if(inputs.any { overlap(location.offset,location.bytes,base+it.offset,it.bytes) }) {used=true;break}
                    }
                }
                todo.addAll(flow.successors[at].orEmpty())
            }
            if(used)live.add(if(location is NativeValueFlow.Location.Stack)location.copy(offset=location.offset-endFrame) else location)
        }
        return live
    }
}
