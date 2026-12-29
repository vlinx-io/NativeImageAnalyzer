package io.vlinx.image.analyzer.core

/** Reuse complete subqueries within one root query; cyclic answers remain path-dependent. */
internal class AcyclicQueries<K, V>(private val unknown: V) {
    private val active = HashSet<K>()
    private val cache = HashMap<Pair<K, Boolean>, V>()
    val depth get() = active.size
    var cycleHits = 0
        private set

    fun cycle(): V { cycleHits++; return unknown }

    fun resolve(key: K, mode: Boolean, evaluate: () -> V): V {
        if (active.isEmpty()) cache.clear()
        if (key in active) return cycle()
        val memoKey = key to mode
        cache[memoKey]?.let { return it }
        val before = cycleHits
        active.add(key)
        try {
            val value = evaluate()
            if (cycleHits == before && value != unknown) cache[memoKey] = value
            return value
        } finally { active.remove(key) }
    }
}
