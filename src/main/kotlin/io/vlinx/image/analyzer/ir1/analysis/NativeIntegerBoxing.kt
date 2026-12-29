package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

internal object NativeIntegerBoxing {
    data class Proof(val start: Long, val end: Long, val operand: String, val result: String, val members: Set<Long>, val owner:String)
    fun prepare(method:Method) {
        for(p in discover(method)) method.nativeApiCalls[p.start] = NativeApiCall(p.owner+".valueOf",p.owner,
            listOf(p.operand),p.end,resultBindings=listOf(NativeApiCall.ResultBinding(p.result)))
    }
    fun discover(method: Method): List<Proof> {
        val binary = method.binaryFile
        val full = NativeStaticInitialization.graph(method) ?: return emptyList()
        val scalar = NativeScalarFlow(full)
        val result = arrayListOf<Proof>()
        for (store in full.instructions.values) {
            var flow=full
            if (store.op != "mov") continue
            val dst = NativeValueFlow.memory(store.args[0]) ?: continue
            if (dst.index == null || dst.bytes != 4) continue
            val reg = NativeValueFlow.register(store.args[1]) ?: continue
            val pointer = flow.pointer(store.address, reg) ?: continue
            val cache = pointer.origins.filterIsInstance<NativeValueFlow.Origin.ImageArrayElement>().singleOrNull() ?: continue
            val array = binary.findArrayElementAt(cache.offset) ?: continue
            val width=when(array.className) { "[Ljava.lang.Integer;" -> 4; "[Ljava.lang.Long;" -> 8; else -> continue }
            val owner=if(width==4)"java.lang.Integer" else "java.lang.Long"
            if (array.elementWidth != 4 || array.index != 0L || array.length !in 1..65536) continue
            val fresh = pointer.origins - cache
            if (fresh.isEmpty() || fresh.any { it !is NativeValueFlow.Origin.ThreadLocalLoad && it !is NativeValueFlow.Origin.Call }) continue
            val birth = fresh.map { when(it) {
                is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
                is NativeValueFlow.Origin.Call -> it.address
                else -> error("unreachable")
            } }.toSet()
            val payloads = flow.instructions.values.filter { i ->
                if (i.op != "mov") false else {
                    val mem = NativeValueFlow.memory(i.args[0])
                    mem != null && mem.index == null && mem.offset > 0 && mem.bytes == width &&
                        flow.pointer(i.address, NativeValueFlow.Location.Register(mem.base))?.origins == fresh
                }
            }
            val payload = payloads.singleOrNull() ?: continue
            val mem = NativeValueFlow.memory(payload.args[0])!!
            val value = scalar.value(payload.address, payload.args[1]) ?: continue
            val cacheValue = scalar.value(cache.address, NativeValueFlow.Location.Register(cache.index)) ?: continue
            if (value.atom != cacheValue.atom) continue
            val delta = cacheValue.offset - value.offset
            var valid = true
            for (i in 0 until array.length) {
                val obj = binary.readHeapReference(array.instance.offset, 8L + i * 4L)
                if (obj == null || binary.heapObjectClassName(obj) != owner ||
                    (if(width==4) binary.readHeapWord(obj,mem.offset)?.toLong() else {
                        val low=binary.readHeapWord(obj,mem.offset);val high=binary.readHeapWord(obj,mem.offset+4)
                        if(low==null || high==null)null else (high.toLong() shl 32) or (low.toLong() and 0xffffffffL)
                    }) != (i-delta).toLong()) { valid = false; break }
            }
            if (!valid) continue
            val writes = flow.fieldWrites(store.address,
                NativeValueFlow.Pointer(fresh, NativeValueFlow.Encoding.ADDRESS), mem.offset, width, birth)
            if (writes.missing.isNotEmpty() || writes.sites != setOf(payload.address)) continue
            // Locate the full-width cache index computation, following copies.
            val todo = ArrayDeque<Pair<Long, NativeValueFlow.Location>>()
            val seen = hashSetOf<Pair<Long, NativeValueFlow.Location>>()
            val roots = linkedSetOf<Long>()
            todo.add(cache.address to NativeValueFlow.Location.Register(cache.index))
            while (todo.isNotEmpty()) {
                val key = todo.removeLast()
                if (!seen.add(key)) continue
                for (at in flow.reaching(key.first,key.second)) {
                    val insn = flow.instructions[at]
                    val source = insn?.args?.lastOrNull()?.let(NativeValueFlow::register)
                    if (insn?.op == "mov" && source != null) todo.add(at to source) else roots.add(at)
                }
            }
            fun nextUseful(at:Long):NativeValueFlow.Instruction? {
                var i=flow.instructions[at] ?: return null
                while(i.op=="nop") i=flow.instructions[i.address+i.size] ?: return null
                return i
            }
            val start = if(width==4) roots.singleOrNull()?.let(flow.instructions::get) else {
                flow.instructions.values.filter { i ->
                    val m=i.args.getOrNull(1)?.let(NativeValueFlow::memory)
                    if(i.op!="lea" || NativeScalarEntry.width(i.args[0])!=8 || m?.index!=null || m?.offset!=delta.toLong()) false
                    else {
                        val cmp=nextUseful(i.address+i.size)
                        val branch=cmp?.let { nextUseful(it.address+it.size) }
                        cmp?.op=="cmp" && cmp.args[0]==i.args[0] && NativeValueFlow.number(cmp.args[1])==array.length.toLong() &&
                            branch?.op in setOf("jb","jnae","jc") && scalar.sameBits(i.address,m.base,payload.address,payload.args[1])
                    }
                }.singleOrNull()
            } ?: continue
            if (start.op != "lea" || NativeScalarEntry.width(start.args[0]) != width) continue
            val input = NativeValueFlow.memory(start.args[1]) ?: continue
            if (input.index != null || input.offset != delta.toLong()) continue
            val inputReg = input.base
            val operand = if(width==8)inputReg else if (inputReg.matches(Regex("r[89]|r1[0-5]"))) inputReg + "d" else "e" + inputReg.drop(1)
            if (if(width==4) scalar.value(start.address,operand) != value else !scalar.sameBits(start.address,operand,payload.address,payload.args[1])) continue
            val cmp = nextUseful(start.address+start.size) ?: continue
            val branch = nextUseful(cmp.address+cmp.size) ?: continue
            if(cmp.op != "cmp" || cmp.args[0] != start.args[0] || NativeValueFlow.number(cmp.args[1]) != array.length.toLong()) continue
            if(branch.op !in setOf("jb", "jnae", "jc")) continue
            val cachedPath = NativeValueFlow.number(branch.args.first()) ?: continue
            val end = payload.address + payload.size
            val cachedRegion = flow.region(setOf(cachedPath),end)
            val allocatedRegion = flow.region(setOf(branch.address+branch.size),end)
            if(cache.address !in cachedRegion || cache.address in allocatedRegion || birth.any { it in cachedRegion || it !in allocatedRegion }) continue
            if(width==8) {
                val redundant=cachedRegion.mapNotNull { at ->
                    val i=flow.instructions[at] ?: return@mapNotNull null
                    if(i.op !in setOf("jae","jnb","jnc"))return@mapNotNull null
                    val pred=flow.predecessors[at]?.singleOrNull()?.let(flow.instructions::get) ?: return@mapNotNull null
                    if(pred.op!="cmp" || NativeScalarEntry.width(pred.args[0])!=4 || NativeValueFlow.number(pred.args[1])!=array.length.toLong() ||
                        scalar.value(pred.address,pred.args[0])!=value.copy(offset=value.offset+delta))return@mapNotNull null
                    at
                }.toSet()
                if(redundant.isNotEmpty()) flow=NativeValueFlow.create(flow.instructions.values.map { i ->
                    if(i.address in redundant) i.copy(mnemonic="jmp",operands="0x"+(i.address+i.size).toString(16)) else i
                },exceptionTargets=flow.exceptionTargets,terminatingCalls=flow.terminatingCalls,preservedCalls=flow.preservedCalls) ?: continue
            }
            val members = flow.region(setOf(start.address),end)
            if((members-end-start.address).any { at -> flow.predecessors[at].orEmpty().any { it !in members } }) continue
            if (members.size > 200 || end !in members || members.any { flow.exceptionTargets[it].orEmpty().isNotEmpty() }) continue
            // The region must have a single continuation and no cycle.
            val active = hashSetOf<Long>();val completed=hashSetOf<Long>()
            fun closed(at:Long):Boolean {
                if(at==end || at in completed)return true
                if(!active.add(at))return false
                val insn=flow.instructions[at]?:return false
                if(insn.op.startsWith("j") && NativeValueFlow.number(insn.args.first()) !in flow.instructions)return false
                val next=flow.successors[at].orEmpty()
                if(next.isEmpty() || !next.all(::closed))return false
                active.remove(at);completed.add(at);return true
            }
            if (!closed(start.address)) continue
            val local = NativeValueFlow.create(members.sorted().map(flow.instructions::getValue),
                terminatingCalls = flow.terminatingCalls.intersect(members), preservedCalls = flow.preservedCalls.filterKeys { it in members }) ?: continue
            val type = NativeAllocationTypes.forRegion(binary,flow,local)?.typeAt(payload.address,NativeValueFlow.Location.Register(mem.base))
            if(type != owner) continue
            val allocCalls = fresh.filterIsInstance<NativeValueFlow.Origin.Call>().map { it.address }.toSet()
            val goodStores = members.all { at ->
                if(at==end) true else {
                    val i=flow.instructions.getValue(at)
                    val dst=NativeValueFlow.memory(i.args.first())
                    when {
                        i.op=="call" -> at in allocCalls
                        dst==null || i.op in setOf("cmp","test","nop") || i.op.startsWith("prefetch") -> true
                        i.op!="mov" -> false
                        dst.base=="rsp" && dst.index==null -> true
                        dst.base=="r15" && dst.index==null && dst.bytes==8 -> fresh.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().any { it.offset==dst.offset }
                        else -> {
                            val owner=local.pointer(at,NativeValueFlow.Location.Register(dst.base))
                            owner!=null && owner.origins.isNotEmpty() && fresh.containsAll(owner.origins) &&
                                dst.index==null && (dst.bytes==4 && dst.offset==0L || at==payload.address && dst.bytes==width)
                        }
                    }
                }
            }
            if(!goodStores) continue
            val safeReads = (members-end).all { at ->
                val i=flow.instructions.getValue(at)
                i.op=="lea" || i.op=="nop" || i.op.startsWith("prefetch") || i.args.withIndex().all { (index,op) ->
                    val memory=NativeValueFlow.memory(op)
                    memory==null || index==0 && i.op=="mov" || memory.base in setOf("rsp","r15") || at==cache.address
                }
            }
            if(!safeReads)continue
            val commits = (members-end).map(flow.instructions::getValue).filter { i ->
                i.op=="mov" && NativeValueFlow.memory(i.args[0])?.base=="r15"
            }
            if(commits.isEmpty() || !commits.all { i ->
                val dst=NativeValueFlow.memory(i.args[0])!!
                val origin=fresh.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().singleOrNull { it.offset==dst.offset }
                val birthInsn=origin?.address?.let(flow.instructions::get)
                val baseValue=birthInsn?.let { scalar.value(i.address,it.args[0]) }
                val extent=((mem.offset+mem.bytes+7)/8*8).toInt()
                baseValue!=null && scalar.value(i.address,i.args[1])==baseValue.copy(offset=baseValue.offset+extent)
            })continue
            val arrays=NativeVarargsAnalysis(method)
            val outputs=NativeRegionOutputs.live(flow,start.address,end,{ target ->
                NativeStaticInitialization.graph(binary,target,false)?.let(NativeSavedRegisters::prove).orEmpty()
            }, { target -> NativeCallInputs.registers(method,target) },
                { target -> NativeTailSafepoint.isPreservingStub(binary.svmMapping().getMethodName(target)) },
                if(NativeFloatingReturnAbsent.prove(method))setOf("rax") else setOf("rax","xmm0"),
                {at,slot->NativeCallerStackExit.excludes(flow,at,slot){target->binary.svmMapping().getMethodName(target)=="com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters"}}) { target -> arrays.stackInputs(target) }
            if(outputs==null)continue
            val preserved=outputs.all { loc ->
                if(loc == NativeValueFlow.Location.Register(mem.base)) true
                else if(loc is NativeValueFlow.Location.Register && scalar.sameBits(start.address,loc.name,end,loc.name)) true
                else if(NativeZeroExtended32.prove(flow,start.address,loc) && NativeZeroExtended32.prove(flow,end,loc) &&
                    scalar.value(start.address,loc)?.let { it==scalar.value(end,loc) }==true)true
                else if(loc is NativeValueFlow.Location.Register && loc.name in setOf("rax","rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13")) {
                    val low=if(loc.name.matches(Regex("r[89]|r1[0-5]")))loc.name+"d" else "e"+loc.name.drop(1)
                    (scalar.value(start.address,low)?.let { it==scalar.value(end,low) }==true ||
                        NativeScalarEntry.register(flow,start.address,low,4)?.let { it==NativeScalarEntry.register(flow,end,low,4) }==true) &&
                        NativeRegisterUpperBits.unused(flow,end,loc.name,{NativeCallInputs.registers(method,it)},{NativeTailSafepoint.isPreservingStub(binary.svmMapping().getMethodName(it))})
                } else false
            }
            if(!preserved)continue
            if (!NativeContinuationFlags.unused(flow, end)) continue
            result.add(Proof(start.address,end,operand,mem.base,members-end,owner))
        }
        return result.distinctBy { it.start }
    }
}
