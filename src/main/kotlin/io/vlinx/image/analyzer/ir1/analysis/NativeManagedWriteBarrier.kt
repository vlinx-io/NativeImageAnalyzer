package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

/** Discard only a closed SVM card-mark region following a proved reference-array store. */
internal object NativeManagedWriteBarrier {
    fun continuation(method: Method, start: Long, arrayDescriptor: String): Long? {
        if (!arrayDescriptor.startsWith("[L") && !arrayDescriptor.startsWith("[[")) return null
        val full = NativeStaticInitialization.graph(method) ?: return null
        val head = full.instructions[start] ?: return null
        val memory = head.args.getOrNull(1)?.let(NativeValueFlow::memory) ?: return null
        if (head.op != "mov" || memory.bytes != 4 || memory.offset != 0L || memory.index != null) return null
        val store = full.predecessors[start]?.singleOrNull()?.let(full.instructions::get) ?: return null
        val target = store.args.firstOrNull()?.let(NativeValueFlow::memory) ?: return null
        if (store.op != "mov" || target.base != memory.base || target.index == null || target.scale != 4 ||
            target.bytes != 4 || target.offset != 8L) return null
        fun useful(at: Long): NativeValueFlow.Instruction? {
            var i = full.instructions[at] ?: return null
            while (i.op == "nop") i = full.instructions[i.address + i.size] ?: return null
            return i
        }
        val test = useful(head.address + head.size) ?: return null
        val branch = useful(test.address + test.size) ?: return null
        if (test.op != "test" || NativeValueFlow.number(test.args.last()) != 2L || branch.op != "jne" ||
            NativeValueFlow.register(test.args.first()) != NativeValueFlow.register(head.args.first())) return null
        val end = branch.address + branch.size
        val members = full.region(setOf(start), end)
        if (end !in members || members.size > 100 || (members - start - end).any { at ->
                full.predecessors[at].orEmpty().any { it !in members } }) return null
        val active = hashSetOf<Long>(); val seen = hashSetOf<Long>()
        fun closed(at: Long): Boolean {
            if (at == end || at in seen) return true
            if (!active.add(at)) return false
            val i = full.instructions[at] ?: return false
            if (full.exceptionTargets[at].orEmpty().isNotEmpty() || i.op == "call") return false
            if (i.op.startsWith("j") && NativeValueFlow.number(i.args.first()) !in full.instructions) return false
            val next = full.successors[at].orEmpty()
            if (next.isEmpty() || !next.all(::closed)) return false
            active.remove(at); seen.add(at); return true
        }
        if (!closed(start)) return null
        val flow = NativeValueFlow.create(members.sorted().map(full.instructions::getValue), entryArguments = true,
            entryPointerRegisters = setOf(memory.base)) ?: return null
        val owner = flow.pointer(start, NativeValueFlow.Location.Register(memory.base)) ?: return null
        val stores = (members - end).map(full.instructions::getValue).filter {
            it.op == "mov" && it.args.firstOrNull()?.let(NativeValueFlow::memory) != null
        }
        // Java array length is a signed int; 2^35 bounds every payload, including long[].
        if (stores.isEmpty() || stores.any { !NativeGcMetadata(flow).isCardWrite(it.address, owner, 1L shl 35) }) return null
        fun cardRead(at: Long, operand: String): Boolean {
            val m = NativeValueFlow.memory(operand) ?: return false
            return stores.any { s -> s.args.first() == operand &&
                (listOf(m.base) + listOfNotNull(m.index)).all { reg ->
                    flow.reaching(at, NativeValueFlow.Location.Register(reg)) ==
                        flow.reaching(s.address, NativeValueFlow.Location.Register(reg))
                }
            }
        }
        val allowed = setOf("mov", "test", "cmp", "lea", "and", "sub", "shr", "nop", "jmp", "je", "jne")
        if ((members - end).any { at ->
            val i = full.instructions.getValue(at)
            i.op !in allowed || i.op !in setOf("lea", "nop") && i.args.withIndex().any { (index, operand) ->
                NativeValueFlow.memory(operand) != null && !(at == start && index == 1 ||
                    i.op == "mov" && index == 0 && i in stores || i.op == "cmp" && cardRead(at, operand))
            }
        }) return null
        val arrays = NativeVarargsAnalysis(method)
        val outputs = NativeRegionOutputs.live(full, start, end,
            { targetAddress -> NativeStaticInitialization.graph(method.binaryFile, targetAddress, false)?.let(NativeSavedRegisters::prove).orEmpty() },
            { targetAddress -> NativeCallInputs.registers(method, targetAddress) },
            { targetAddress -> NativeTailSafepoint.isPreservingStub(method.binaryFile.svmMapping().getMethodName(targetAddress)) }
        ) { targetAddress -> arrays.stackInputs(targetAddress) }
        if (outputs == null || outputs.isNotEmpty() || !NativeContinuationFlags.unused(full, end)) return null
        return end
    }
}
