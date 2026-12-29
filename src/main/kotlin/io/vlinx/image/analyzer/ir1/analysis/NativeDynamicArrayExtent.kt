package io.vlinx.image.analyzer.ir1.analysis

/** Match the full-width TLAB reservation for a nonnegative int array length:
 * base + alignUp(headerBytes + length * elementBytes, alignment). */
internal object NativeDynamicArrayExtent {
    fun commits(flow: NativeValueFlow, owner: NativeValueFlow.Pointer, length: NativeScalarFlow.Value,
                elementBytes: Int): Set<Long>? {
        val scalar = NativeScalarFlow(flow)
        return commits(flow, owner, elementBytes) { at, operand -> scalar.value(at, operand) == length }
    }
    fun commits(flow: NativeValueFlow, owner: NativeValueFlow.Pointer, elementBytes: Int,
                sameLength: (Long, String) -> Boolean): Set<Long>? {
        if (owner.encoding != NativeValueFlow.Encoding.ADDRESS || elementBytes !in setOf(1,2,4,8)) return null
        val scalar = NativeScalarFlow(flow)
        fun single(before: Long, operand: String): NativeValueFlow.Instruction? {
            val root = scalar.wordDefinitions(before,operand)?.singleOrNull() ?: return null
            return flow.instructions[root.address]
        }
        fun size(before: Long, operand: String): Boolean = NativeArrayExtentShape.prove(flow, before, operand, elementBytes, sameLength)
        val result = linkedSetOf<Long>()
        val births = owner.origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>()
        if (births.isEmpty()) return null
        for (birth in births) {
            val local = owner.copy(origins=setOf(birth))
            val matches = flow.instructions.values.filter { store ->
                val memory = store.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (store.op != "mov" || memory?.base != "r15" || memory.index != null || memory.bytes != 8 || memory.offset != birth.offset) return@filter false
                val end = single(store.address,store.args.last()) ?: return@filter false
                if (end.op != "add" || NativeScalarEntry.width(end.args.first()) != 8) return@filter false
                val added = NativeValueFlow.register(end.args.last()) ?: return@filter false
                flow.pointer(end.address,added) == local && size(end.address,end.args.first())
            }
            result.add(matches.singleOrNull()?.address ?: return null)
        }
        return result
    }
}
