package io.vlinx.image.analyzer.ir1.analysis

/** Size of a fresh TLAB allocation, from its bump and reservation store. The
 * caller separately proves the hub/type and matching slow allocation paths. */
internal object NativeAllocationExtent {
    data class Extent(val bytes: Long, val commits: Set<Long>)
    fun prove(flow: NativeValueFlow, owner: NativeValueFlow.Pointer): Extent? {
        if (owner.encoding != NativeValueFlow.Encoding.ADDRESS) return null
        val births = owner.origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>()
        if (births.isEmpty()) return null
        val scalar = NativeScalarFlow(flow)
        val sizes = linkedSetOf<Long>()
        val commits = linkedSetOf<Long>()
        for (birth in births) {
            val candidates = flow.instructions.values.mapNotNull { i ->
                if (i.op != "lea" || NativeScalarEntry.width(i.args.first()) != 8) return@mapNotNull null
                val memory = NativeValueFlow.memory(i.args.last()) ?: return@mapNotNull null
                if (memory.index != null || memory.offset !in 8..1_000_000 || memory.offset % 8 != 0L) return@mapNotNull null
                val pointer = flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) ?: return@mapNotNull null
                if (pointer != owner.copy(origins = setOf(birth))) return@mapNotNull null
                val writes = flow.instructions.values.filter { store ->
                    val destination = store.args.firstOrNull()?.let(NativeValueFlow::memory)
                    store.op == "mov" && destination?.base == "r15" && destination.index == null &&
                        destination.offset == birth.offset && destination.bytes == 8 &&
                        scalar.sameBits(store.address, store.args.last(), i.address + i.size, i.args.first())
                }
                if (writes.size != 1) return@mapNotNull null
                memory.offset to writes.single().address
            }
            val candidate = candidates.singleOrNull() ?: return null
            sizes.add(candidate.first); commits.add(candidate.second)
        }
        return Extent(sizes.singleOrNull() ?: return null, commits)
    }
}
