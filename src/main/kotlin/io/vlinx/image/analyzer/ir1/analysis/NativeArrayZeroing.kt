package io.vlinx.image.analyzer.ir1.analysis

/** Complete zero fills for the payload [8, aligned allocation size). */
internal object NativeArrayZeroing {
    data class Fill(val entry: Long, val exit: Long, val members: Set<Long>, val store: Long)
    fun prove(flow: NativeValueFlow, owner: NativeValueFlow.Pointer, elementBytes: Int,
              sameLength: (Long, String) -> Boolean): List<Fill> {
        val scalar = NativeScalarFlow(flow)
        fun root(at: Long, op: String) = scalar.wordDefinitions(at, op)?.singleOrNull()?.let { flow.instructions[it.address] }
        fun next(i: NativeValueFlow.Instruction): NativeValueFlow.Instruction? {
            var value = flow.instructions[i.address + i.size] ?: return null
            val seen = hashSetOf<Long>()
            while (value.op == "nop" && seen.add(value.address)) value = flow.instructions[value.address + value.size] ?: return null
            return value
        }
        val result = arrayListOf<Fill>()
        for (store in flow.instructions.values) {
            if (store.op == "rep stosb") {
                val dest = root(store.address, "rdi") ?: continue
                if (dest.op != "lea" || NativeScalarEntry.width(dest.args[0]) != 8) continue
                val m = NativeValueFlow.memory(dest.args[1]) ?: continue
                if (m.index != null || m.offset != 8L || flow.pointer(dest.address, NativeValueFlow.Location.Register(m.base)) != owner) continue
                val count = root(store.address, "rcx") ?: continue
                if (count.op != "lea" || NativeScalarEntry.width(count.args[0]) != 8) continue
                val size = NativeValueFlow.memory(count.args[1]) ?: continue
                if (size.index != null || size.offset != -8L || !NativeArrayExtentShape.prove(flow, count.address, size.base, elementBytes, sameLength)) continue
                val zero = scalar.value(store.address, "eax") ?: continue
                if (zero.atom != null || zero.offset != 0) continue
                result.add(Fill(store.address, store.address + store.size, setOf(store.address), store.address))
                continue
            }
            if (store.op != "mov" || NativeValueFlow.number(store.args.last()) != 0L) continue
            val m = NativeValueFlow.memory(store.args[0]) ?: continue
            if (m.bytes != 8 || m.scale != 1 || m.offset != 0L || m.index == null ||
                flow.pointer(store.address, NativeValueFlow.Location.Register(m.base)) != owner) continue
            val step = next(store) ?: continue
            if (step.op != "lea" || step.args[0] != m.index || NativeScalarEntry.width(step.args[0]) != 8) continue
            val add = NativeValueFlow.memory(step.args[1]) ?: continue
            if (add.base != m.index || add.index != null || add.offset != 8L) continue
            val test = next(step) ?: continue
            if (test.op != "cmp" || test.args[1] != m.index || NativeScalarEntry.width(test.args[0]) != 8) continue
            if (!NativeArrayExtentShape.prove(flow, test.address, test.args[0], elementBytes, sameLength)) continue
            val branch = next(test) ?: continue
            if (branch.op !in setOf("ja", "jnbe") || NativeValueFlow.number(branch.args[0]) != store.address) continue
            val definitions = flow.reaching(test.address, NativeValueFlow.Location.Register(m.index))
            val initial = (definitions - step.address).singleOrNull()?.let(flow.instructions::get) ?: continue
            if (definitions != setOf(initial.address, step.address) || initial.op != "mov" ||
                NativeScalarEntry.width(initial.args[0]) !in setOf(4,8) || NativeValueFlow.number(initial.args[1]) != 8L) continue
            val loop = NativeNaturalLoop.prove(flow, test.address) ?: continue
            val required = setOf(store.address, step.address, test.address, branch.address)
            if (!loop.members.containsAll(required) || loop.members.any { it !in required && flow.instructions[it]?.op != "nop" }) continue
            if (loop.normalExits != setOf(branch.address + branch.size)) continue
            result.add(Fill(test.address, branch.address + branch.size, loop.members, store.address))
        }
        return result
    }
}
