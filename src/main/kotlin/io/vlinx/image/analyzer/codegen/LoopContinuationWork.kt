package io.vlinx.image.analyzer.codegen

/** Empty jump blocks do not make the continuing edge empty: work in a successor
 * must stay after the guard, including work in the eventual latch. */
internal object LoopContinuationWork {
    fun <T> has(start: T, barriers: Set<T>, successors: (T) -> Collection<T>, work: (T) -> Boolean): Boolean {
        val todo=ArrayDeque<T>();todo.add(start)
        val seen=HashSet<T>()
        while (todo.isNotEmpty()) {
            val node=todo.removeLast()
            if (node in barriers || !seen.add(node)) continue
            if (work(node)) return true
            todo.addAll(successors(node))
        }
        return false
    }
}
