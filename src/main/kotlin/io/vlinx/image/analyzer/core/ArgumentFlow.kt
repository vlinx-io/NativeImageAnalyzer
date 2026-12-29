package io.vlinx.image.analyzer.core

/** Preserve provenance when a caller forwards its own parameters unchanged. */
internal object ArgumentFlow {
    /** A possible unchanged pointer origin can contradict a shape inferred for that parameter. */
    fun mayForward(e: Expr, location: Loc): Boolean {
        val todo = ArrayDeque(listOf(e))
        val seen = HashSet<SsaValue>()
        while (todo.isNotEmpty()) when (val x = todo.removeLast()) {
            is Expr.Entry -> if (x.width == 8 && x.loc == location) return true
            is Expr.Use -> if (x.width == 8 && seen.add(x.value)) {
                x.value.def?.let(todo::add) ?: todo.addAll(x.value.phiInputs?.values.orEmpty())
            }
            is Expr.Select -> if (x.width == 8) { todo.add(x.yes); todo.add(x.no) }
            else -> {}
        }
        return false
    }

    /** Pick a declared reference type that satisfies every assignment constraint. */
    fun constrainedType(bounds: Set<String>, subtype: (String, String) -> Boolean): String? =
        bounds.singleOrNull { candidate -> bounds.all { candidate == it || subtype(candidate, it) } }

    fun parameters(e: Expr, locations: Set<Loc>): Set<Loc>? {
        val todo = ArrayDeque(listOf(e))
        val seen = HashSet<SsaValue>()
        val result = HashSet<Loc>()
        while (todo.isNotEmpty()) when (val x = todo.removeLast()) {
            is Expr.Entry -> if (x.loc in locations) result.add(x.loc) else return null
            is Expr.Use -> if (seen.add(x.value)) {
                val v = x.value
                if (v.def != null) todo.add(v.def!!)
                else todo.addAll(v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return null)
            }
            else -> return null
        }
        return result.takeIf { it.isNotEmpty() }
    }

    /** Every forwarding origin must reach an independently declared reference.
     * Declarations bound values; they are not concrete runtime observations.
     * Unknown leaves and cycles with no declaration remain unknown. */
    fun <K> declaredReferences(start: K, declaration: (K) -> String?, sources: (K) -> Collection<K>): Set<String>? {
        val todo = ArrayDeque(listOf(start))
        val seen = HashSet<K>()
        val result = HashSet<String>()
        val declared = HashSet<K>()
        val users = HashMap<K, MutableSet<K>>()
        while (todo.isNotEmpty()) {
            val key = todo.removeLast()
            if (!seen.add(key)) continue
            val type = declaration(key)
            if (type != null) { result.add(type); declared.add(key); continue }
            val origins = sources(key)
            if (origins.isEmpty()) return null
            for (origin in origins) users.getOrPut(origin) { HashSet() }.add(key)
            todo.addAll(origins)
        }
        // A separate unanchored recursive branch cannot borrow a declaration
        // from a sibling branch. Every visited node must reach a declaration.
        todo.addAll(declared)
        val anchored = HashSet<K>()
        while (todo.isNotEmpty()) {
            val key = todo.removeLast()
            if (anchored.add(key)) todo.addAll(users[key].orEmpty())
        }
        return result.takeIf { it.isNotEmpty() && anchored.containsAll(seen) }
    }

    fun <K, V> observed(start: K, types: (K) -> Collection<V>, sources: (K) -> Collection<K>): Set<V> {
        val todo = ArrayDeque(listOf(start))
        val seen = HashSet<K>()
        val result = HashSet<V>()
        while (todo.isNotEmpty()) {
            val key = todo.removeLast()
            if (!seen.add(key)) continue
            result.addAll(types(key))
            todo.addAll(sources(key))
        }
        return result
    }
}
