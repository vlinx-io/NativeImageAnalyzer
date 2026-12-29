package io.vlinx.image.analyzer.ir1.analysis

/** Summaries of freshly returned objects, derived from native stores and copies. */
internal object NativeReturnedField {
    /** Every returning path must pass a store of a call result into the returned object's field. */
    fun producers(flow: NativeValueFlow, fieldOffset: Long): Set<Long>? {
        val results = linkedSetOf<Long>()
        val returns = flow.instructions.values.filter { it.op == "ret" }
        if (returns.isEmpty()) return null
        for (ret in returns) {
            val owner = flow.pointer(ret.address, NativeValueFlow.Location.Register("rax")) ?: return null
            val stores = HashMap<Long, Long>()
            for (insn in flow.instructions.values) {
                if (insn.op != "mov" || insn.args.size != 2) continue
                val memory = NativeValueFlow.memory(insn.args[0]) ?: continue
                if (memory.index != null || memory.offset != fieldOffset || memory.bytes != 4) continue
                if (flow.pointer(insn.address, NativeValueFlow.Location.Register(memory.base)) != owner) continue
                val source = NativeValueFlow.register(insn.args[1]) ?: continue
                val pointer = flow.pointer(insn.address, source) ?: continue
                if (pointer.encoding != NativeValueFlow.Encoding.COMPRESSED_REFERENCE) continue
                val origin = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Call ?: continue
                stores[insn.address] = origin.address
            }
            val todo = ArrayDeque<Long>(); todo.add(ret.address)
            val seen = HashSet<Long>()
            var hit = false
            while (todo.isNotEmpty()) {
                val at = todo.removeLast()
                if (!seen.add(at)) continue
                val producer = stores[at]
                if (producer != null) { results.add(producer); hit = true; continue }
                val insn = flow.instructions.getValue(at)
                val memory = insn.args.firstOrNull()?.let { NativeValueFlow.memory(it) }
                if (insn.op !in setOf("cmp", "test", "lea", "nop") && !insn.op.startsWith("prefetch") &&
                    memory != null && memory.base !in setOf("rsp", "r15")) {
                    // Different origins do not establish non-aliasing. Permit only
                    // mathematically disjoint writes (including SVM card tables).
                    // Unknown heap stores may overwrite the summarized field.
                    if (!NativeMemoryDisjoint(flow).excludes(at, memory, owner, fieldOffset + 4)) return null
                }
                // Calls after initialization could mutate an escaped object.
                if (insn.op == "call") return null
                val predecessors = flow.predecessors[at].orEmpty()
                if (predecessors.isEmpty()) return null
                todo.addAll(predecessors)
            }
            if (!hit) return null
        }
        return results.takeIf { it.isNotEmpty() }
    }

    /** Copy-only scalar provenance, allowing 32-bit integer argument moves. */
    fun entryArgument(flow: NativeValueFlow, before: Long, operand: String): String? {
        val location = NativeValueFlow.register(operand) ?: return null
        val todo = ArrayDeque<Pair<Long, NativeValueFlow.Location>>(); todo.add(before to location)
        val seen = HashSet<Pair<Long, NativeValueFlow.Location>>()
        val roots = HashSet<String>()
        while (todo.isNotEmpty()) {
            val use = todo.removeLast()
            if (!seen.add(use)) continue
            val definitions = flow.reaching(use.first, use.second)
            if (definitions.isEmpty()) return null
            for (address in definitions) {
                if (address == Long.MIN_VALUE) {
                    val reg = use.second as? NativeValueFlow.Location.Register ?: return null
                    if (reg.name !in listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")) return null
                    roots.add(reg.name); continue
                }
                val insn = flow.instructions[address] ?: return null
                if (insn.op != "mov" || insn.args.size != 2) return null
                val target = NativeValueFlow.register(insn.args[0]) ?: NativeValueFlow.stack(insn.args[0])
                if (target != use.second) return null
                if (target is NativeValueFlow.Location.Register && insn.args[0] !in setOf(target.name,
                        "e" + target.name.removePrefix("r"), target.name + "d")) return null
                val src = NativeValueFlow.register(insn.args[1]) ?: NativeValueFlow.stack(insn.args[1]) ?: return null
                if (src is NativeValueFlow.Location.Register && insn.args[1] !in setOf(src.name,
                        "e" + src.name.removePrefix("r"), src.name + "d")) return null
                if (src is NativeValueFlow.Location.Stack && src.bytes !in setOf(4, 8)) return null
                todo.add(address to src)
            }
        }
        return roots.singleOrNull()
    }
}
