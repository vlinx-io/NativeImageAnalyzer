package io.vlinx.image.analyzer.ir1.analysis

/** Postdominance on paths reaching a normal return. Throw-only paths do not
 * invent a continuation, and simple reachability is never a merge proof. */
internal class NormalPostdominators<T>(edges: Map<T, Set<T>>, returns: Set<T>) {
    private val live = linkedSetOf<T>()
    val sets: Map<T, Set<T>>
    init {
        val predecessors = edges.keys.associateWith { linkedSetOf<T>() }
        edges.forEach { (from, targets) -> targets.forEach { predecessors[it]?.add(from) } }
        val todo = ArrayDeque(returns)
        while (todo.isNotEmpty()) {
            val at = todo.removeFirst()
            if (live.add(at)) todo.addAll(predecessors[at].orEmpty())
        }
        val result = live.associateWith { if (it in returns) setOf(it) else live.toSet() }.toMutableMap()
        var changed: Boolean
        do {
            changed = false
            for (at in live) {
                if (at in returns) continue
                val successors = edges[at].orEmpty().filter { it in live }
                val common = successors.map { result.getValue(it) }.reduceOrNull { a, b -> a intersect b }.orEmpty() + at
                if (common != result[at]) { result[at] = common; changed = true }
            }
        } while (changed)
        sets = result
    }
    fun immediate(at: T): T? {
        val strict = sets[at].orEmpty() - at
        return strict.singleOrNull { candidate -> strict.none { other -> other != candidate && candidate in sets[other].orEmpty() } }
    }
}
