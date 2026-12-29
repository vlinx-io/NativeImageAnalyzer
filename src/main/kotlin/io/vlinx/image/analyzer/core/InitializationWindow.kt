package io.vlinx.image.analyzer.core

/** Statements that may execute between an allocation and a candidate initialization. */
internal object InitializationWindow {
    data class Point(val block: Long, val statement: Stmt)

    fun prior(blocks: Map<Long, SsaBlock>, live: Set<Long>, target: Stmt, allocation: CallSite,
              successors: (Long) -> List<Long>): List<Point>? {
        val home = live.firstOrNull { b -> blocks.getValue(b).stmts.any { it === target } } ?: return null
        val predecessors = HashMap<Long, MutableList<Long>>()
        for (b in live) for (next in successors(b)) if (next in live)
            predecessors.getOrPut(next) { ArrayList() }.add(b)
        val work = ArrayDeque(listOf(home to blocks.getValue(home).stmts.indexOfFirst { it === target }))
        val seen = HashSet<Pair<Long, Int>>()
        val emitted = java.util.IdentityHashMap<Stmt, Boolean>()
        val out = ArrayList<Point>()
        var foundAllocation = false
        while (work.isNotEmpty()) {
            val position = work.removeLast()
            if (!seen.add(position)) continue
            val (block, end) = position
            val statements = blocks.getValue(block).stmts
            var reachedAllocation = false
            for (i in end - 1 downTo 0) {
                val statement = statements[i]
                if (statement is Stmt.Call && statement.site === allocation) {
                    reachedAllocation = true
                    foundAllocation = true
                    break
                }
                if (statement !== target && emitted.put(statement, true) == null)
                    out.add(Point(block, statement))
            }
            if (reachedAllocation) continue
            val incoming = predecessors[block].orEmpty()
            if (incoming.isEmpty()) return null // An incoming path has no proven allocation.
            for (pred in incoming) work.add(pred to blocks.getValue(pred).stmts.size)
        }
        return out.takeIf { foundAllocation }
    }
}
