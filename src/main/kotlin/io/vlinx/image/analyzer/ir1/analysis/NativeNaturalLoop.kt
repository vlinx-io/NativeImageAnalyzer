package io.vlinx.image.analyzer.ir1.analysis

/** Natural loops proved from the unstructured native graph. Header dominance
 * separates nested loops even when their instructions share one SCC. */
internal object NativeNaturalLoop {
    data class Loop(val members: Set<Long>, val normalExits: Set<Long>)
    fun throwOnly(flow: NativeValueFlow, start: Long): Boolean {
        val visiting = hashSetOf<Long>()
        val proven = hashSetOf<Long>()
        fun visit(at: Long): Boolean {
            if (at in proven) return true
            if (visiting.size >= 512 || !visiting.add(at)) return false
            val insn = flow.instructions[at] ?: return false
            if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) return false
            if (at in flow.terminatingCalls) { visiting.remove(at); proven.add(at); return true }
            if (insn.op.startsWith("j") && NativeValueFlow.number(insn.args.first()) !in flow.instructions) return false
            if (insn.op != "jmp" && at + insn.size !in flow.instructions) return false
            val next = flow.successors[at].orEmpty()
            if (next.isEmpty() || !next.all(::visit)) return false
            visiting.remove(at); proven.add(at)
            return true
        }
        return visit(start)
    }
    fun prove(flow: NativeValueFlow, header: Long): Loop? {
        if (header !in flow.instructions) return null
        fun reachable(starts: Collection<Long>, backwards: Boolean = false, stop: Long? = null): Set<Long> {
            val seen = linkedSetOf<Long>()
            val todo = ArrayDeque(starts)
            while (todo.isNotEmpty()) {
                val at = todo.removeLast()
                if (at == stop || !seen.add(at)) continue
                todo.addAll((if (backwards) flow.predecessors else flow.successors)[at].orEmpty())
            }
            return seen
        }
        val entry = flow.instructions.keys.minOrNull() ?: return null
        val bypass = reachable(listOf(entry), stop = header)
        val fromHeader = reachable(listOf(header))
        val tails = flow.predecessors[header].orEmpty().filter { it in fromHeader && it !in bypass }
        if (tails.isEmpty()) return null
        val members = reachable(tails, backwards = true, stop = header) + header
        if (members.any { it in bypass }) return null
        // Unknown transfers cannot establish a normal continuation.
        for (at in members) {
            val insn = flow.instructions.getValue(at)
            if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) return null
            if (insn.op.startsWith("j") && NativeValueFlow.number(insn.args.first()) !in flow.instructions) return null
        }
        val normal = reachable(flow.instructions.values.filter { it.op == "ret" }.map { it.address }, backwards = true)
        val outward = members.flatMap { flow.successors[it].orEmpty() }.filter { it !in members }.toSet()
        if (outward.any { it !in normal && !throwOnly(flow, it) }) return null
        val exits = outward.filter { it in normal }.toSet()
        return Loop(members, exits)
    }
}
