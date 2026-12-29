package io.vlinx.image.analyzer

/** Selection only: class names establish package membership, not code ownership. */
internal object ClassFilters {
    /** An explicit query remains authoritative. Default selection excludes
     * classes only when the caller has positive internal/platform evidence. */
    fun include(className: String, filters: List<String>, includeInternal: Boolean,
                internal: () -> Boolean): Boolean {
        if (className.isBlank()) return false
        if (filters.isNotEmpty()) return matchesAny(className, filters)
        return includeInternal || !internal()
    }

    fun packages(classNames: Collection<String>): List<String> = classNames
        .map { it.substringBeforeLast('.', "") }
        .filter { it.isNotBlank() }
        .distinct()
        .sorted()

    fun matches(className: String, filter: String): Boolean {
        val packageName = when {
            filter.endsWith(".**") -> filter.removeSuffix(".**")
            filter.endsWith(".*") -> filter.removeSuffix(".*")
            else -> return className == filter
        }
        return className.startsWith("$packageName.")
    }

    fun matchesAny(className: String, filters: Collection<String>): Boolean =
        filters.any { matches(className, it) }
}
