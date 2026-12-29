package io.vlinx.image.analyzer.core

/** Join references using only established hierarchy relationships. */
internal object ReferenceJoins {
    fun common(
        types: Collection<String>,
        subtype: (String, String) -> Boolean,
        superChain: (String) -> List<String>,
        interfaces: (String) -> Set<String>
    ): String? {
        if (types.isEmpty()) return null
        if (types.size == 1) return types.single()
        // An interface's superclass chain need not contain Object. If an observed
        // type already contains all the others, that relationship is sufficient.
        types.firstOrNull { candidate -> types.all { subtype(it, candidate) } }?.let { return it }
        val chains = types.map(superChain)
        val common = chains.first().firstOrNull { c -> chains.all { c in it } } ?: return null
        if (common != "java.lang.Object") return common
        return types.map(interfaces).reduce { a, b -> a intersect b }.singleOrNull() ?: common
    }
}
