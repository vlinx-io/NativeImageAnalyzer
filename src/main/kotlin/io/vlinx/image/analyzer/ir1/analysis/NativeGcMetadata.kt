package io.vlinx.image.analyzer.ir1.analysis

/** SVM's guarded aligned/unaligned card-marking lowering. A recognized card table is
 * allocator metadata, disjoint from every managed object's payload, not just its holder.
 */
internal class NativeGcMetadata(private val flow: NativeValueFlow) {
    private fun definition(before: Long, register: String) =
        flow.reaching(before, NativeValueFlow.Location.Register(register)).singleOrNull()?.let { flow.instructions[it] }

    private fun header(before: Long, register: String, owner: NativeValueFlow.Pointer,
        active: MutableSet<Pair<Long, String>> = hashSetOf()): Boolean {
        if (!active.add(before to register)) return false
        val result = flow.reaching(before, NativeValueFlow.Location.Register(register)).all { address ->
            val insn = flow.instructions[address] ?: return@all false
            if (insn.op !in setOf("mov", "movsxd", "movzx")) return@all false
            val source = NativeValueFlow.register(insn.args.last())
            if (source != null) return@all header(address, source.name, owner, active)
            val memory = NativeValueFlow.memory(insn.args.last()) ?: return@all false
            memory.index == null && memory.offset == 0L && memory.bytes == 4 &&
                flow.pointer(address, NativeValueFlow.Location.Register(memory.base)) == owner
        }
        active.remove(before to register)
        return result
    }

    private fun requiresEdge(before: Long, branch: Long, next: Long): Boolean {
        val todo = ArrayDeque<Long>()
        todo.add(flow.instructions.keys.minOrNull()!!)
        val seen = HashSet<Long>()
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (!seen.add(address)) continue
            if (address == before) return false
            for (successor in flow.successors[address].orEmpty()) {
                if (address != branch || successor != next) todo.add(successor)
            }
        }
        return true
    }

    fun isCardWrite(before: Long, owner: NativeValueFlow.Pointer, objectSize: Long, knownAligned: Boolean = false): Boolean {
        val insn = flow.instructions[before] ?: return false
        if (insn.op != "mov" || NativeValueFlow.number(insn.args.last()) != 0L) return false
        val memory = NativeValueFlow.memory(insn.args[0]) ?: return false
        if (memory.bytes != 1) return false
        val aligned = memory.index != null
        if (aligned) {
            if (!NativeMemoryDisjoint(flow).excludes(before, memory, owner, objectSize)) return false
            val mask = definition(before, memory.base) ?: return false
            val chunk = -(NativeValueFlow.number(mask.args.last()) ?: return false)
            val shift = definition(before, memory.index!!) ?: return false
            val count = NativeValueFlow.number(shift.args.last())?.toInt() ?: return false
            if (chunk !in 1..(1L shl 30) || count !in 1..31) return false
            val sub = definition(shift.address, memory.index) ?: return false
            val startRegister = NativeValueFlow.register(sub.args.last()) ?: return false
            val start = definition(sub.address, startRegister.name) ?: return false
            val objectsStart = NativeValueFlow.memory(start.args.last())?.offset ?: return false
            val tableSize = (chunk + (1L shl count) - 1) shr count
            if (memory.offset + tableSize > objectsStart) return false
        } else {
            // The one-byte unaligned card table is padded to the object alignment (8 bytes)
            // immediately before the object. This is the same SVM layout used by heap parsing.
            if (memory.offset != -8L || flow.pointer(before, NativeValueFlow.Location.Register(memory.base)) != owner) return false
        }
        // Fresh small aligned allocations need no UNALIGNED_BIT branch. The
        // address/table bounds above still have to prove this is allocator metadata.
        if (aligned && knownAligned) return true
        return flow.instructions.values.any { branch ->
            if (branch.op !in setOf("je", "jz", "jne", "jnz")) return@any false
            val test = flow.predecessors[branch.address]?.singleOrNull()?.let { flow.instructions[it] } ?: return@any false
            // SVM ObjectHeaderImpl.UNALIGNED_BIT, distinct from the hub and remembered-set bits.
            if (test.op != "test" || NativeValueFlow.number(test.args.last()) != 1L) return@any false
            val tested = NativeValueFlow.register(test.args.first()) ?: return@any false
            if (!header(test.address, tested.name, owner)) return@any false
            val target = NativeValueFlow.number(branch.args.first()) ?: return@any false
            val zero = if (branch.op in setOf("je", "jz")) target else branch.address + branch.size
            val nonzero = if (branch.op in setOf("jne", "jnz")) target else branch.address + branch.size
            requiresEdge(before, branch.address, if (aligned) zero else nonzero)
        }
    }
}
