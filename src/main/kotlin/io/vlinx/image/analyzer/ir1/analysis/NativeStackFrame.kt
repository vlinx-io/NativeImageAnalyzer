package io.vlinx.image.analyzer.ir1.analysis

/** Native addresses relative to entry RSP. Unknown or conflicting frame positions
 * stay unknown; a spill offset is never assumed to be an incoming argument.
 */
internal class NativeStackFrame(private val flow: NativeValueFlow) {
    private val abi = flow.abi
    private val sp = abi.stackPtrReg
    private val before = HashMap<Long, Map<String, Long>>()

    init {
        val entry = flow.instructions.keys.minOrNull()!!
        val after = HashMap<Long, Map<String, Long>>()
        val todo = ArrayDeque<Long>()
        todo.add(entry)
        while (todo.isNotEmpty()) {
            val at = todo.removeFirst()
            val incoming = flow.predecessors[at].orEmpty().mapNotNull { previous ->
                after[previous]?.let { state ->
                    if (at in flow.exceptionTargets[previous].orEmpty()) {
                        // An in-method Java exception handler resumes in the
                        // caller's frame. Only SP is restored by unwinding;
                        // allocatable registers and arbitrary frame aliases are not.
                        if (flow.instructions[previous]?.let(NativeValueFlow::isCall) == true) state.filterKeys { it == sp } else emptyMap()
                    } else state
                }
            } + if (at == entry) listOf(mapOf(sp to 0L)) else emptyList()
            if (incoming.isEmpty()) continue
            val merged = incoming.first().filter { (register, offset) -> incoming.all { it[register] == offset } }
            if (before[at] == merged && at in after) continue
            before[at] = merged
            after[at] = transfer(flow.instructions.getValue(at), merged)
            todo.addAll(flow.successors[at].orEmpty())
        }
    }

    fun address(at: Long, operand: String): Long? {
        val memory = NativeValueFlow.memory(operand, arm64 = abi.isAarch64) ?: return null
        if (memory.index != null) return null
        val base = before[at]?.get(memory.base) ?: return null
        return plus(base, memory.offset)
    }

    fun isStackRegister(at: Long, register: String): Boolean = before[at]?.containsKey(register) == true

    private fun plus(a: Long, b: Long): Long? = try { Math.addExact(a, b) } catch (_: ArithmeticException) { null }

    private fun transfer(insn: NativeValueFlow.Instruction, input: Map<String, Long>): Map<String, Long> {
        val effect = InsnWriteEffects.of(insn.mnemonic, insn.operands, abi.isAarch64) ?: return emptyMap()
        val result = input.toMutableMap()
        effect.writes.forEach(result::remove)
        val args = insn.args
        fun set(register: String?, value: Long?) {
            if (register != null) { if (value == null) result.remove(register) else result[register] = value }
        }
        if (NativeValueFlow.isCall(insn)) return input.filterKeys { it == sp }
        if (abi.isAarch64) {
            val destination = NativeValueFlow.register(args.firstOrNull().orEmpty(), arm64 = true)?.name
            when (insn.op) {
                "mov" -> if (args.size == 2 && destination != null) set(destination, input[NativeValueFlow.register(args[1], arm64 = true)?.name])
                "add", "sub" -> if (args.size == 3 && destination != null) {
                    val src = NativeValueFlow.register(args[1], arm64 = true)?.name
                    val imm = NativeValueFlow.number(args[2])
                    val delta = imm?.let { if (insn.op == "add") it else if (it != Long.MIN_VALUE) -it else null }
                    if (src != null && delta != null) set(destination, input[src]?.let { plus(it, delta) })
                }
                else -> {
                    // Pre-index `[sp, #-N]!` or post-index `[sp], #N` writeback
                    for (i in args.indices) {
                        val raw = args[i].trim()
                        if (raw.startsWith("[sp,") && raw.endsWith("]!")) {
                            val imm = NativeValueFlow.number(raw.substringAfter(',').dropLast(2))
                            if (imm != null) set(sp, input[sp]?.let { plus(it, imm) })
                        } else if (raw == "[sp]" && i + 1 < args.size) {
                            val imm = NativeValueFlow.number(args[i + 1])
                            if (imm != null) set(sp, input[sp]?.let { plus(it, imm) })
                        }
                    }
                }
            }
            return result
        }
        val destination = NativeValueFlow.register(args.firstOrNull().orEmpty())?.name
        if (insn.op in setOf("push", "pushfq")) set("rsp", input["rsp"]?.let { plus(it, -8) })
        else if (insn.op in setOf("pop", "popfq")) set("rsp", input["rsp"]?.let { plus(it, 8) }.takeUnless { destination == "rsp" })
        else if (args.firstOrNull() == destination) {
            when (insn.op) {
                "mov" -> set(destination, input[args.last()])
                "lea" -> {
                    val memory = NativeValueFlow.memory(args.last())
                    set(destination, memory?.takeIf { it.index == null }?.let { m -> input[m.base]?.let { plus(it, m.offset) } })
                }
                "add", "sub" -> {
                    val number = NativeValueFlow.number(args.last())
                    val delta = number?.let { if (insn.op == "add") it else if (it != Long.MIN_VALUE) -it else null }
                    set(destination, delta?.let { d -> input[destination]?.let { plus(it, d) } })
                }
            }
        }
        return result
    }
}
