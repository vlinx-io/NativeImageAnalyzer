package io.vlinx.image.analyzer.core

/** Recover Enum's immutable constructor state, retaining every other byte store. */
internal object RuntimeEnumConstruction {
    data class Write(val offset: Long, val bytes: ByteArray)
    data class Identity(val name: String, val ordinal: Int)

    fun identity(writes: List<Write>, nameOffset: Long, ordinalOffset: Long,
                 stringAt: (Long) -> String?): Identity? {
        if (nameOffset < 4 || ordinalOffset < 4 || kotlin.math.abs(nameOffset - ordinalOffset) < 4) return null
        val bytes = HashMap<Long, Byte>()
        for (write in writes) for ((i, byte) in write.bytes.withIndex()) {
            val at = write.offset + i
            if (at !in nameOffset until nameOffset + 4 && at !in ordinalOffset until ordinalOffset + 4) continue
            // Multiple stores may clear and then initialize a slot. That needs
            // an ordered constructor proof; do not silently choose the last one.
            if (bytes.putIfAbsent(at, byte)?.let { it != byte } == true) return null
        }
        fun word(offset: Long): Long? {
            var value = 0L
            for (i in 0..3) value = value or (((bytes[offset + i] ?: return null).toLong() and 255) shl (8 * i))
            return value
        }
        val name = stringAt((word(nameOffset) ?: return null) * 8) ?: return null
        val ordinal = word(ordinalOffset)?.takeIf { it <= Int.MAX_VALUE }?.toInt() ?: return null
        if (!name.matches(Regex("[A-Za-z_$][A-Za-z0-9_$]*"))) return null
        return Identity(name, ordinal)
    }

    fun validSequence(identities: List<Identity>): Boolean = identities.isNotEmpty() &&
        identities.map { it.name }.distinct().size == identities.size &&
        identities.map { it.ordinal }.sorted() == identities.indices.toList()

    /** Every normal completion must execute this allocation, and it cannot repeat. */
    fun onceOnNormalPaths(entry: Long, home: Long, returns: Set<Long>, successors: Map<Long, List<Long>>): Boolean {
        fun reachable(start: Collection<Long>, stop: Long? = null): Set<Long> {
            val seen = HashSet<Long>(); val work = ArrayDeque(start)
            while (work.isNotEmpty()) {
                val at = work.removeLast()
                if (at == stop || !seen.add(at)) continue
                work.addAll(successors[at].orEmpty())
            }
            return seen
        }
        return home in reachable(listOf(entry)) && returns.isNotEmpty() &&
            home !in reachable(successors[home].orEmpty()) &&
            reachable(listOf(entry), home).none { it in returns }
    }
}
