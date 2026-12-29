package io.vlinx.image.analyzer.binfile

/** Extend a conservative disassembly through direct native branches and
 * metadata-proved exception entries. The next method remains a hard bound. */
internal object NativeMethodExtent {
    data class Instruction(val address: Long, val size: Int, val op: String, val target: Long? = null)
    fun end(instructions: List<Instruction>, start: Long, conservativeEnd: Long, limit: Long,
            exceptionReturns: Map<Long, Long>, terminatingCalls: Set<Long> = emptySet(),
            entryHandlers: Set<Long>? = null, followOrdinaryBranches: Boolean = true): Long {
        val code = instructions.associateBy { it.address }
        val todo = ArrayDeque<Long>()
        exceptionReturns.filterKeys { it in start..conservativeEnd }.values
            .filter { it in conservativeEnd until limit && (entryHandlers == null || it in entryHandlers) }.forEach(todo::add)
        // Walk ordinary entry-reachable edges too. The conservative extent can
        // end inside a cold instruction, not necessarily on a block boundary.
        // Calls are deliberately not followed into other functions.
        if (followOrdinaryBranches) todo.add(start)
        var end = conservativeEnd
        val seen = HashSet<Long>()
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at < start || at >= limit || (!followOrdinaryBranches && at < conservativeEnd) || !seen.add(at)) continue
            val i = code[at] ?: return conservativeEnd
            if (i.size <= 0 || at + i.size > limit) return conservativeEnd
            end = maxOf(end, at + i.size)
            if (i.op in setOf("ret", "retq", "ud2", "int3", "hlt") || at in terminatingCalls) continue
            if (i.op.startsWith("j")) {
                i.target?.let(todo::add) ?: return conservativeEnd
                if (i.op == "jmp") continue
            }
            if (i.op == "call") exceptionReturns[at + i.size]?.takeIf {
                at >= conservativeEnd || it < conservativeEnd || entryHandlers == null || it in entryHandlers
            }?.let(todo::add)
            todo.add(at + i.size)
        }
        return end
    }
}
