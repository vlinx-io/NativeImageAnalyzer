package io.vlinx.image.analyzer.core

/** A vtable slot identifies a contract; inferred parameter text can change between rounds. */
internal class VirtualDeclarations {
    private val declarations = HashMap<Pair<String, Long>, String>()

    fun record(owner: String, slot: Long, declaration: String): Boolean =
        declarations.put(owner to slot, declaration) != declaration

    fun forOwner(owner: String): Set<String> = declarations.entries
        .filter { it.key.first == owner }.map { it.value }.toSet()
}
