package io.vlinx.image.analyzer.ir1.analysis

/** Proves the empty-String copy fast path of a two-String concatenation.
 * Callers establish the String constructor/helper signatures and immutable String operands.
 */
internal object NativeConcatJoin {
    private data class Reference(val address: Long, val location: NativeValueFlow.Location, val compressed: Boolean)
    private fun roots(flow: NativeValueFlow, before: Long, location: NativeValueFlow.Location,
                      compressed: Boolean = false): Set<Reference>? {
        val todo = ArrayDeque<Reference>()
        todo.add(Reference(before, location, compressed))
        val seen = HashSet<Reference>()
        val roots = linkedSetOf<Reference>()
        while (todo.isNotEmpty()) {
            val use = todo.removeLast()
            if (!seen.add(use)) continue
            val definitions = flow.reaching(use.address, use.location)
            if (definitions.isEmpty()) return null
            for (at in definitions) {
                val insn = flow.instructions[at]
                val source = insn?.args?.getOrNull(1)?.let { NativeValueFlow.register(it) ?: NativeValueFlow.stack(it) }
                val mem = insn?.args?.getOrNull(1)?.let(NativeValueFlow::memory)
                if (insn?.op == "lea" && !use.compressed && mem?.base == "r14" && mem.index != null &&
                    mem.scale == 8 && mem.offset == 0L && NativeScalarEntry.width(insn.args[0]) == 8) {
                    todo.add(Reference(at, NativeValueFlow.Location.Register(mem.index), true))
                } else if (insn?.op == "mov" && source != null) {
                    val destination = NativeValueFlow.register(insn.args[0]) ?: NativeValueFlow.stack(insn.args[0])
                    if (destination != use.location) return null
                    val bytes = if (use.compressed) 4 else 8
                    fun width(operand: String) = NativeScalarEntry.width(operand) ?: NativeValueFlow.stack(operand)?.bytes
                    if (width(insn.args[0]) != bytes || width(insn.args[1]) != bytes) return null
                    todo.add(Reference(at, source, use.compressed))
                } else roots.add(Reference(at, use.location, use.compressed))
            }
        }
        return roots.takeIf { it.isNotEmpty() }
    }

    private fun requiresEdge(flow: NativeValueFlow, use: Long, branch: Long, successor: Long): Boolean {
        val todo = ArrayDeque<Long>(); todo.add(use)
        val seen = HashSet<Long>()
        var hit = false
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (!seen.add(at)) continue
            val predecessors = flow.predecessors[at].orEmpty()
            if (predecessors.isEmpty()) return false
            for (pred in predecessors) {
                if (pred == branch) {
                    if (at != successor) return false
                    hit = true
                } else todo.add(pred)
            }
        }
        return hit
    }

    fun emptyCopy(flow: NativeValueFlow, copyCall: Long, contentCall: Long): Boolean {
        val content = roots(flow, contentCall, NativeValueFlow.Location.Register("rdx")) ?: return false
        for (branch in flow.instructions.values) {
            if (branch.op !in setOf("je", "jz")) continue
            val compare = flow.predecessors[branch.address].orEmpty().singleOrNull()?.let { flow.instructions[it] } ?: continue
            if (compare.op != "cmp" || compare.args.size != 2 || NativeValueFlow.number(compare.args[1]) != 0L) continue
            val length = NativeValueFlow.memory(compare.args[0]) ?: continue
            if (length.base != "r14" || length.index == null || length.scale != 8 || length.offset != 4L || length.bytes != 4) continue
            val loadAddress = flow.reaching(compare.address, NativeValueFlow.Location.Register(length.index)).singleOrNull() ?: continue
            val load = flow.instructions[loadAddress] ?: continue
            if (load.op != "mov") continue
            val value = NativeValueFlow.memory(load.args.getOrNull(1).orEmpty()) ?: continue
            if (value.offset != 4L || value.bytes != 4) continue
            val compressed = value.base == "r14" && value.index != null && value.scale == 8
            if (value.index != null && !compressed) continue
            val objectRegister = if (compressed) value.index!! else value.base
            if (roots(flow, loadAddress, NativeValueFlow.Location.Register(objectRegister), compressed) != content) continue
            val zero = NativeValueFlow.number(branch.args.first()) ?: continue
            if (requiresEdge(flow, copyCall, branch.address, zero) &&
                requiresEdge(flow, contentCall, branch.address, branch.address + branch.size)) return true
        }
        return false
    }
}
