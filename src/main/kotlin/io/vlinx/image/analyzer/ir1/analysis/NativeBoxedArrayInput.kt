package io.vlinx.image.analyzer.ir1.analysis

/** Native ABI binding of int arguments unboxed from a reflection Object[].
 * Each incoming value needs a matching wrapper type guard and the payload
 * layout independently recovered from that wrapper's mapped getter. */
internal object NativeBoxedArrayInput {
    fun integer(flow: NativeValueFlow, before: Long, operand: String, array: NativeValueFlow.Pointer,
                hubType: (Long) -> String?, payload: (String) -> NativeFieldRead.Read?): Int? {
        val scalar = NativeScalarFlow(flow)
        val value = scalar.value(before, operand) ?: return null
        if (value.offset != 0) return null
        val atom = value.atom ?: return null
        val roots = atom.alternatives.ifEmpty { setOf(NativeScalarFlow.Definition(atom.address, atom.location)) }
        val indices = roots.map { root ->
            val load = flow.instructions[root.address] ?: return null
            if (NativeScalarEntry.width(load.args.first()) != 4) return null
            val memory = NativeValueFlow.memory(load.args.last()) ?: return null
            if (memory.base != "r14" || memory.index == null || memory.scale != 8) return null
            val input = NativeFieldRead.scalar(flow, load.address, memory.index, array) ?: return null
            if (input.bytes != 4 || input.offset < 8 || input.offset % 4 != 0L) return null
            val guards = flow.instructions.values.mapNotNull { cmp ->
                if (cmp.op != "cmp") return@mapNotNull null
                val hub = NativeValueFlow.number(cmp.args.last()) ?: return@mapNotNull null
                val type = hubType(hub) ?: return@mapNotNull null
                val shape = when (type) {
                    "java.lang.Integer" -> "mov" to 4
                    "java.lang.Byte" -> "movsx" to 1
                    "java.lang.Short" -> "movsx" to 2
                    "java.lang.Character" -> "movzx" to 2
                    else -> return@mapNotNull null
                }
                if (load.op != shape.first || memory.bytes != shape.second ||
                    payload(type) != NativeFieldRead.Read(memory.offset, memory.bytes)) return@mapNotNull null
                val shift = scalar.wordDefinitions(cmp.address, cmp.args.first())?.singleOrNull()
                    ?.let { flow.instructions[it.address] } ?: return@mapNotNull null
                if (shift.op != "shr" || NativeValueFlow.number(shift.args.last()) != 5L ||
                    NativeScalarEntry.width(shift.args.first()) != 4) return@mapNotNull null
                val header = scalar.wordDefinitions(shift.address, shift.args.first())?.singleOrNull()
                    ?.let { flow.instructions[it.address] } ?: return@mapNotNull null
                val headerMemory = header.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return@mapNotNull null
                if (header.op != "mov" || headerMemory.base != "r14" || headerMemory.index == null ||
                    headerMemory.scale != 8 || headerMemory.offset != 0L || headerMemory.bytes != 4 ||
                    NativeFieldRead.scalar(flow, header.address, headerMemory.index, array) != input) return@mapNotNull null
                val branch = flow.instructions[cmp.address + cmp.size] ?: return@mapNotNull null
                val target = branch.args.firstOrNull()?.let(NativeValueFlow::number) ?: return@mapNotNull null
                val equal = when (branch.op) { "je", "jz" -> true; "jne", "jnz" -> false; else -> return@mapNotNull null }
                val yes = if (equal) target else branch.address + branch.size
                val no = if (equal) branch.address + branch.size else target
                if (load.address !in flow.region(setOf(yes), before) || load.address in flow.region(setOf(no), before) ||
                    load.address in flow.region(setOf(flow.instructions.keys.minOrNull()!!), branch.address)) return@mapNotNull null
                type
            }.distinct()
            if (guards.size != 1) return null
            ((input.offset - 8) / 4).takeIf { it <= Int.MAX_VALUE }?.toInt() ?: return null
        }
        return indices.distinct().singleOrNull()
    }
}
