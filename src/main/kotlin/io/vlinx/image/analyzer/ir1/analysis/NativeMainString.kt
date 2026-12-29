package io.vlinx.image.analyzer.ir1.analysis

/** Typed String[] entry elements and their compact backing arrays. Callers must
 * restrict this to a Java main entry and prove no intervening array mutation. */
internal class NativeMainString(val flow: NativeValueFlow) {
    data class Input(val index: Long, val load: NativeValueFlow.Instruction)
    data class Bytes(val input: Input, val load: NativeValueFlow.Instruction, val decode: NativeValueFlow.Instruction, val index: String)
    private val scalar = NativeScalarFlow(flow)
    fun definition(at: Long, operand: String): NativeValueFlow.Instruction? {
        val seen = HashSet<Pair<Long, String>>()
        fun follow(before: Long, value: String): NativeValueFlow.Instruction? {
            if (!seen.add(before to value)) return null
            val i = scalar.wordDefinitions(before, value)?.singleOrNull()?.let { flow.instructions[it.address] } ?: return null
            if (i.op == "mov" && i.args.all { NativeScalarEntry.width(it) == 4 } &&
                (NativeValueFlow.register(i.args.last()) != null || NativeValueFlow.stack(i.args.last()) != null))
                return follow(i.address, i.args.last())
            return i
        }
        return follow(at, operand)
    }
    fun input(at: Long, operand: String): Input? {
        val load = definition(at, operand) ?: return null
        val memory = load.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return null
        if (load.op != "mov" || memory.index != null || memory.bytes != 4 || memory.offset < 8 || memory.offset % 4 != 0L ||
            NativeScalarEntry.register(flow, load.address, memory.base, 8) != "rdi") return null
        return Input((memory.offset - 8) / 4, load)
    }
    fun stableAt(input: Input, before: Long): Boolean {
        val todo = ArrayDeque<Long>(); todo.addAll(flow.predecessors[before].orEmpty())
        val seen = HashSet<Long>(); var reached = false
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at == input.load.address) { reached = true; continue }
            if (!seen.add(at)) continue
            val i = flow.instructions[at] ?: return false
            if (i.op == "call") return false
            val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if (memory != null && i.op !in setOf("cmp", "test", "lea", "nop") && NativeValueFlow.stack(i.args.first()) == null) return false
            val previous = flow.predecessors[at].orEmpty()
            if (previous.isEmpty()) return false
            todo.addAll(previous)
        }
        return reached
    }
    fun bytes(at: Long, operand: String): Bytes? {
        val decode = definition(at, operand) ?: return null
        val memory = decode.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return null
        if (decode.op != "lea" || memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.offset != 0L) return null
        val load = definition(decode.address, memory.index) ?: return null
        val field = load.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return null
        if (load.op != "mov" || field.base != "r14" || field.index == null || field.scale != 8 || field.offset != 4L || field.bytes != 4) return null
        return Bytes(input(load.address, field.index) ?: return null, load, decode, memory.index)
    }
    fun sameInput(at: Long, operand: String, input: Input) = definition(at, operand)?.address == input.load.address
    fun sameBytes(at: Long, operand: String, bytes: Bytes) = definition(at, operand)?.address == bytes.load.address
    fun length(at: Long, operand: String, bytes: Bytes): Boolean {
        val load = definition(at, operand) ?: return false
        val memory = load.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return false
        return load.op == "mov" && memory.base == "r14" && memory.index != null && memory.scale == 8 && memory.offset == 4L &&
            memory.bytes == 4 && sameBytes(load.address, memory.index, bytes)
    }
    fun coder(at: Long, operand: String, input: Input): Boolean {
        val load = definition(at, operand) ?: return false
        val memory = load.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return false
        return load.op in setOf("movsx", "movzx", "mov") && memory.base == "r14" && memory.index != null && memory.scale == 8 &&
            memory.offset == 12L && memory.bytes == 1 && sameInput(load.address, memory.index, input)
    }
}
