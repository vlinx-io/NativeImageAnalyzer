package io.vlinx.image.analyzer.core

/** Shared FullyInitialized records, with the initializer flag bound by an
 * independent native runtime reader. Unrelated object fields are not flags. */
internal object ClassInitializerStates {
    fun withoutInitializer(records: Map<Long, ByteArray>, stateSlot: Int, flagSlot: Int): Long? {
        if (records.size != 2) return null
        val size = records.values.map { it.size }.distinct().singleOrNull() ?: return null
        if (size !in 12..4096 || stateSlot < 4 || stateSlot % 4 != 0 || stateSlot > size - 4 ||
            flagSlot !in 4 until size || flagSlot in stateSlot until stateSlot + 4) return null
        val states = records.values.map { it.slice(stateSlot until stateSlot + 4) }.distinct()
        if (states.size != 1 || states.single().all { it == 0.toByte() }) return null
        if (records.values.map { it[flagSlot].toInt() }.toSet() != setOf(0, 1)) return null
        return records.entries.singleOrNull { it.value[flagSlot] == 0.toByte() }?.key
    }

    data class Parents(val superclass: String?, val interfaces: List<String>)

    /** All interfaces are checked conservatively, including ones whose default
     * method status is unknown. Unknown parents or a cycle cannot prove safety. */
    fun closure(owner: String, parents: (String) -> Parents?, absent: (String) -> Boolean): Set<String>? {
        val done = linkedSetOf<String>(); val active = hashSetOf<String>()
        fun visit(name: String): Boolean {
            if (name in done) return true
            if (active.size >= 256 || !active.add(name) || !absent(name)) return false
            val edges = parents(name) ?: return false
            if (edges.superclass?.let { !visit(it) } == true || edges.interfaces.any { !visit(it) }) return false
            active.remove(name); done.add(name); return true
        }
        return done.takeIf { visit(owner) }
    }
}
