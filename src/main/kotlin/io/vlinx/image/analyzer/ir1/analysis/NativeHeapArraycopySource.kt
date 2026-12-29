package io.vlinx.image.analyzer.ir1.analysis

/** Prove that a native arraycopy argument is the element address of one image object. */
internal object NativeHeapArraycopySource {
    fun offset(flow: NativeValueFlow, before: Long, sourceArgument: String): Long? {
        val source = NativeValueFlow.register(sourceArgument) ?: return null
        val todo = ArrayDeque<Pair<Long, NativeValueFlow.Location>>()
        val seen = HashSet<Pair<Long, NativeValueFlow.Location>>()
        val offsets = HashSet<Long>()
        todo.add(before to source)
        while (todo.isNotEmpty()) {
            val use = todo.removeLast()
            if (!seen.add(use)) continue
            val definitions = flow.reaching(use.first, use.second)
            if (definitions.isEmpty()) return null
            for (address in definitions) {
                val insn = flow.instructions[address] ?: return null
                val destination = NativeValueFlow.register(insn.args[0]) ?: NativeValueFlow.stack(insn.args[0])
                if (destination != use.second) return null
                if (destination is NativeValueFlow.Location.Register && insn.args[0] != destination.name) return null
                if (destination is NativeValueFlow.Location.Stack && destination.bytes != 8) return null
                val operand = insn.args.getOrNull(1) ?: return null
                if (insn.op == "mov") {
                    val input = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return null
                    if (input is NativeValueFlow.Location.Register && operand != input.name) return null
                    if (input is NativeValueFlow.Location.Stack && input.bytes != 8) return null
                    todo.add(address to input)
                } else if (insn.op == "lea") {
                    val memory = NativeValueFlow.memory(operand) ?: return null
                    // SVM byte-array element address. A field load with this same
                    // textual offset is not an address and must never match.
                    if (memory.index != null || memory.offset != 8L) return null
                    val pointer = flow.pointer(address, NativeValueFlow.Location.Register(memory.base)) ?: return null
                    if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS) return null
                    val origin = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: return null
                    offsets.add(origin.offset)
                } else return null
            }
        }
        return offsets.singleOrNull()
    }
}
