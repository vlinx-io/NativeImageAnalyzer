package io.vlinx.image.analyzer.ir1.analysis

/** A compressed field decode with a separate, proved zero-reference path. */
internal object NativeNullableFieldRead {
    fun reference(flow: NativeValueFlow, before: Long, operand: String, owner: NativeValueFlow.Pointer): NativeFieldRead.Read? {
        val reads = linkedSetOf<NativeFieldRead.Read>(); val zeros = linkedSetOf<Long>()
        val seen = HashSet<Pair<Long, String>>()
        fun follow(at: Long, value: String): Boolean {
            if (!seen.add(at to value)) return true
            val location = NativeValueFlow.register(value) ?: NativeValueFlow.stack(value) ?: return false
            val defs = flow.reaching(at, location)
            if (defs.isEmpty()) return false
            for (definition in defs) {
                val i = flow.instructions[definition] ?: return false
                if (i.op == "mov" && NativeScalarEntry.width(i.args.first()) == 8 && NativeScalarEntry.width(i.args.last()) == 8) {
                    if (i.args.last() == "r14") zeros.add(i.address)
                    else if (!follow(i.address, i.args.last())) return false
                } else if (i.op == "lea") {
                    val memory = NativeValueFlow.memory(i.args.last()) ?: return false
                    if (memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.offset != 0L) return false
                    reads.add(NativeFieldRead.scalar(flow, i.address, memory.index, owner)?.takeIf { it.bytes == 4 } ?: return false)
                } else return false
            }
            return true
        }
        if (!follow(before, operand)) return null
        val field = reads.singleOrNull() ?: return null
        for (zero in zeros) {
            val branch = flow.predecessors[zero]?.singleOrNull()?.let(flow.instructions::get) ?: return null
            if (branch.op !in setOf("je", "jz") || NativeValueFlow.number(branch.args.first()) != zero) return null
            val test = flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get) ?: return null
            if (test.op != "test" || test.args.size != 2 || test.args[0] != test.args[1]) return null
            if (NativeFieldRead.scalar(flow, test.address, test.args[0], owner) != field) return null
        }
        return field
    }
}
