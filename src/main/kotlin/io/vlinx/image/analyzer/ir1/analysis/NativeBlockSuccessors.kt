package io.vlinx.image.analyzer.ir1.analysis

/** First native block boundaries reachable from a block entry. An incomplete
 * graph, external transfer or caught exception prevents pruning IR edges. */
internal object NativeBlockSuccessors {
    fun targets(flow: NativeValueFlow, start: Long, boundaries: Set<Long>): Set<Long>? {
        if (start !in flow.instructions) return null
        val exits = linkedSetOf<Long>()
        val seen = hashSetOf<Long>()
        val pending = ArrayDeque<Long>()
        pending.add(start)
        while (pending.isNotEmpty()) {
            val at = pending.removeLast()
            if (at in boundaries && (at != start || at in seen)) {
                exits.add(at)
                continue
            }
            if (!seen.add(at)) continue
            val insn = flow.instructions[at] ?: return null
            if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) return null
            if (insn.op.startsWith("j") && NativeValueFlow.number(insn.args.first()) !in flow.instructions) return null
            val terminal = at in flow.terminatingCalls || insn.op in setOf("ret", "retf", "ud2", "int3", "hlt")
            if (!terminal && insn.op != "jmp" && at + insn.size !in flow.instructions) return null
            val next = flow.successors[at].orEmpty()
            if (next.isEmpty() && !terminal) return null
            pending.addAll(next)
        }
        return exits
    }
}
