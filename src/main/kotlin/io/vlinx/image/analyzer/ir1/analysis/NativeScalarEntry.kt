package io.vlinx.image.analyzer.ir1.analysis

/** Bit-width-preserving copies from an ABI entry register, independent of IR0 values. */
internal object NativeScalarEntry {
    private val general = setOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")

    fun width(operand: String, arm64: Boolean = false): Int? {
        if (arm64) {
            val t = operand.trim().lowercase()
            if (t.startsWith("[")) return NativeValueFlow.stack(operand, arm64 = true, defaultBytes = 8)?.bytes
            if (t.startsWith("x") && t.drop(1).toIntOrNull() in 0..30) return 8
            if (t.startsWith("w") && t.drop(1).toIntOrNull() in 0..30) return 4
            return null
        }
        NativeValueFlow.stack(operand)?.let { return it.bytes }
        val register = NativeValueFlow.register(operand)?.name ?: return null
        if (register.startsWith("xmm")) return null
        return when (operand) {
            register -> 8
            "e" + register.removePrefix("r"), register + "d" -> 4
            else -> null
        }
    }

    fun register(flow: NativeValueFlow, before: Long, operand: String, bytes: Int, frame: NativeStackFrame? = null): String? {
        return (origin(flow, before, operand, bytes, frame) as? NativeValueFlow.Location.Register)?.name
    }

    fun origin(flow: NativeValueFlow, before: Long, operand: String, bytes: Int, frame: NativeStackFrame? = null): NativeValueFlow.Location? {
        val arm64 = flow.abi.isAarch64
        if (bytes !in setOf(4, 8)) return null
        if (!arm64 && width(operand) != bytes) return null
        val start = NativeValueFlow.register(operand, arm64) ?: NativeValueFlow.stack(operand, arm64, bytes) ?: return null
        if (arm64 && start is NativeValueFlow.Location.Register && width(operand, true) != bytes) return null
        val todo = ArrayDeque<Pair<Long, NativeValueFlow.Location>>(); todo.add(before to start)
        val seen = HashSet<Pair<Long, NativeValueFlow.Location>>()
        val roots = HashSet<NativeValueFlow.Location>()
        val stackFrame by lazy { frame ?: NativeStackFrame(flow) }
        val abiGeneral = flow.abi.intParamSet
        val sp = flow.abi.stackPtrReg
        val minIncoming = flow.abi.incomingStackParamBase
        while (todo.isNotEmpty()) {
            val use = todo.removeLast()
            if (!seen.add(use)) continue
            val definitions = flow.reaching(use.first, use.second)
            if (definitions.isEmpty()) return null
            val slot = use.second as? NativeValueFlow.Location.Stack
            if (slot != null) {
                val memory = if (arm64) "[sp, #${slot.offset}]" else "${if (slot.bytes == 4) "dword" else "qword"} ptr [rsp + ${slot.offset}]"
                val entryOffset = stackFrame.address(use.first, memory) ?: return null
                if (entryOffset >= minIncoming && definitions.all { address -> address == Long.MIN_VALUE ||
                    flow.instructions[address]?.let { insn -> sp in
                        InsnWriteEffects.of(insn.mnemonic, insn.operands, arm64)!!.writes } == true }) {
                    // Keep the physical offset required by the IR0 entry binding.
                    roots.add(slot); continue
                }
            }
            for (address in definitions) {
                if (address == Long.MIN_VALUE) {
                    val root = use.second as? NativeValueFlow.Location.Register ?: return null
                    if (root.name !in abiGeneral) return null
                    roots.add(root); continue
                }
                val insn = flow.instructions[address] ?: return null
                if (arm64) {
                    val src: NativeValueFlow.Location? = when {
                        insn.op == "mov" && insn.args.size == 2 &&
                            NativeValueFlow.register(insn.args[0], true) == use.second &&
                            width(insn.args[0], true) == bytes && width(insn.args[1], true) == bytes ->
                            NativeValueFlow.register(insn.args[1], true)
                        insn.op in setOf("ldr", "ldur") && insn.args.size == 2 &&
                            NativeValueFlow.register(insn.args[0], true) == use.second &&
                            NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0]) == bytes ->
                            NativeValueFlow.stack(insn.args[1], true, bytes)
                        insn.op in setOf("str", "stur") && insn.args.size == 2 &&
                            NativeValueFlow.stack(insn.args[1], true, bytes) == use.second &&
                            width(insn.args[0], true) == bytes ->
                            NativeValueFlow.register(insn.args[0], true)
                        insn.op in setOf("ldp", "ldnp") && insn.args.size == 3 &&
                            NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0]) == bytes -> {
                            val base = NativeValueFlow.stack(insn.args[2], true, bytes)
                            when {
                                base == null -> null
                                NativeValueFlow.register(insn.args[0], true) == use.second -> base
                                NativeValueFlow.register(insn.args[1], true) == use.second -> NativeValueFlow.Location.Stack(base.offset + bytes, bytes)
                                else -> null
                            }
                        }
                        insn.op in setOf("stp", "stnp") && insn.args.size == 3 &&
                            NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0]) == bytes -> {
                            val base = NativeValueFlow.stack(insn.args[2], true, bytes)
                            when {
                                base == null -> null
                                base == use.second -> NativeValueFlow.register(insn.args[0], true)
                                NativeValueFlow.Location.Stack(base.offset + bytes, bytes) == use.second -> NativeValueFlow.register(insn.args[1], true)
                                else -> null
                            }
                        }
                        else -> null
                    }
                    if (src == null) return null
                    todo.add(address to src)
                } else {
                    if (insn.op != "mov" || insn.args.size != 2 || insn.args.any { width(it) != bytes }) return null
                    val target = NativeValueFlow.register(insn.args[0]) ?: NativeValueFlow.stack(insn.args[0])
                    if (target != use.second) return null
                    val source = NativeValueFlow.register(insn.args[1]) ?: NativeValueFlow.stack(insn.args[1]) ?: return null
                    todo.add(address to source)
                }
            }
        }
        return roots.singleOrNull()
    }

    /** A signed unary operation corroborates a line-table candidate's integer width.
     * Copies, constants, pointer arithmetic and post-call values alone are not evidence.
     */
    fun hasNegation(flow: NativeValueFlow, register: String, bytes: Int): Boolean =
        flow.instructions.values.any { insn -> insn.op == "neg" && insn.args.size == 1 &&
            register(flow, insn.address, insn.args[0], bytes) == register }
}
