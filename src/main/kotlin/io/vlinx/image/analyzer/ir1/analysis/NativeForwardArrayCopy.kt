package io.vlinx.image.analyzer.ir1.analysis

/** The operation of a scalar, forward element-copy loop. Allocation, array type,
 * bounds and non-overlap are separate obligations for a caller lifting this to
 * System.arraycopy (which differs from a forward loop on overlapping ranges). */
internal object NativeForwardArrayCopy {
    data class Copy(val start: Long, val end: Long, val sourceBase: String, val targetBase: String,
                    val index: String, val elementBytes: Int, val limitOperand: String,
                    val inclusive: Boolean, val writes: Set<String>)
    fun prove(flow: NativeValueFlow, head: Long): Copy? {
        val load = flow.instructions[head] ?: return null
        if (load.op != "mov" || load.args.size != 2) return null
        val temporary = NativeValueFlow.register(load.args.first()) ?: return null
        val source = NativeValueFlow.memory(load.args.last()) ?: return null
        val index = source.index ?: return null
        if (source.offset != 0L || source.bytes !in setOf(4, 8) || source.scale != source.bytes ||
            NativeScalarEntry.width(load.args.first()) != source.bytes) return null
        fun next(i: NativeValueFlow.Instruction): NativeValueFlow.Instruction? {
            var previous = i.address
            var at = i.address + i.size
            val seen = hashSetOf<Long>()
            while (seen.add(at)) {
                val n = flow.instructions[at] ?: return null
                if (flow.predecessors[at] != setOf(previous)) return null
                if (n.op != "nop") return n
                previous = at
                at += n.size
            }
            return null
        }
        val store = next(load) ?: return null
        if (store.op != "mov" || NativeValueFlow.register(store.args.last()) != temporary ||
            NativeScalarEntry.width(store.args.last()) != source.bytes) return null
        val target = NativeValueFlow.memory(store.args.first()) ?: return null
        if (target.offset != 0L || target.index != index || target.bytes != source.bytes || target.scale != source.scale) return null
        if (temporary.name in setOf(source.base, target.base, index) || index in setOf(source.base, target.base)) return null
        val increment = next(store) ?: return null
        if (increment.op != "inc" || increment.args.singleOrNull() != index) return null
        val compare = next(increment) ?: return null
        if (compare.op != "cmp" || compare.args.first() != index || NativeScalarEntry.width(compare.args.last()) != 8) return null
        val limit = NativeValueFlow.register(compare.args.last()) ?: return null
        if (compare.args.last() != limit.name || limit.name in setOf(index, temporary.name)) return null
        val branch = next(compare) ?: return null
        if (branch.op !in setOf("jl", "jle") || NativeValueFlow.number(branch.args.first()) != head) return null
        val outside = flow.predecessors[head].orEmpty() - branch.address
        if (outside.isEmpty()) return null
        // The loop must enter with zero. Ignore only its own increment producer;
        // no other header path may provide an unknown or nonzero index.
        val roots = flow.reaching(head, NativeValueFlow.Location.Register(index))
        if (increment.address !in roots || roots.size < 2) return null
        for (root in roots - increment.address) {
            val i = flow.instructions[root] ?: return null
            if (i.op != "mov" || i.args.first() != index || NativeValueFlow.number(i.args.last()) != 0L) return null
        }
        return Copy(head, branch.address + branch.size, source.base, target.base, index, source.bytes,
            compare.args.last(), branch.op == "jle", setOf(index, temporary.name))
    }
}
