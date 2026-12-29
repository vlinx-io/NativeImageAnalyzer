package io.vlinx.image.analyzer.ir1.analysis

/** A getter's field comes from the actual receiver and native load, including
 * compressed-reference decoding. No Java field layout is assumed. */
internal object NativeFieldRead {
    data class Read(val offset: Long, val bytes: Int)
    fun reference(flow: NativeValueFlow, before: Long, operand: String, owner: NativeValueFlow.Pointer): Read? {
        val arm64 = flow.abi.isAarch64
        val roots = NativeScalarFlow(flow).wordDefinitions(before, operand) ?: return null
        return roots.map { root ->
            val i = flow.instructions[root.address] ?: return null
            if (arm64) {
                if (i.op != "add" || i.args.size != 4 || i.args[1] != flow.abi.heapBaseReg ||
                    i.args[3].lowercase().replace(" ", "") != "lsl#3") return null
                val idx = NativeValueFlow.register(i.args[2], true)?.name ?: return null
                scalar(flow, i.address, idx, owner)?.takeIf { it.bytes == 4 } ?: return null
            } else {
                if (i.op != "lea" || NativeScalarEntry.width(i.args.first()) != 8) return null
                val memory = NativeValueFlow.memory(i.args.last()) ?: return null
                if (memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.offset != 0L) return null
                scalar(flow, i.address, memory.index, owner)?.takeIf { it.bytes == 4 } ?: return null
            }
        }.distinct().singleOrNull()
    }

    fun scalar(flow: NativeValueFlow, before: Long, operand: String, owner: NativeValueFlow.Pointer): Read? {
        val arm64 = flow.abi.isAarch64
        val active = HashSet<Pair<Long, String>>()
        fun read(at: Long, value: String): Read? {
            if (!active.add(at to value)) return null
            val roots = NativeScalarFlow(flow).wordDefinitions(at, value) ?: return null
            val fields = roots.map { root ->
                val i = flow.instructions[root.address] ?: return null
                if (arm64) {
                    if (i.op in setOf("mov", "uxtb", "uxth", "uxtw", "sxtb", "sxth", "sxtw") && i.args.size == 2) {
                        val src = NativeValueFlow.register(i.args[1], true) ?: return null
                        read(i.address, src.name) ?: return null
                    } else if (i.op in setOf("ldr", "ldur", "ldar", "ldrb", "ldurb", "ldarb", "ldrh", "ldurh", "ldarh", "ldrsb", "ldursb", "ldrsh", "ldursh", "ldrsw", "ldursw") && i.args.size == 2) {
                        val bytes = NativeValueFlow.arm64AccessWidth(i.op, i.args[0])
                        val memory = NativeValueFlow.memory(i.args[1], arm64 = true, defaultBytes = bytes) ?: return null
                        if (memory.index != null || memory.offset < 0 || bytes !in setOf(1, 2, 4, 8) ||
                            flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) != owner) return null
                        Read(memory.offset, bytes)
                    } else return null
                } else {
                    if (i.op !in setOf("mov", "movzx", "movsx", "movsxd")) return null
                    val source = NativeValueFlow.register(i.args.last()) ?: NativeValueFlow.stack(i.args.last())
                    if (source != null) {
                        if (NativeScalarEntry.width(i.args.first()) != 4 || NativeScalarEntry.width(i.args.last()) != 4) return null
                        read(i.address, i.args.last()) ?: return null
                    } else {
                        val memory = NativeValueFlow.memory(i.args.last()) ?: return null
                        if (memory.index != null || memory.offset < 0 || memory.bytes !in setOf(1, 2, 4, 8) ||
                            flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) != owner) return null
                        Read(memory.offset, memory.bytes)
                    }
                }
            }
            active.remove(at to value)
            return fields.distinct().singleOrNull()
        }
        return read(before, operand)
    }
}
