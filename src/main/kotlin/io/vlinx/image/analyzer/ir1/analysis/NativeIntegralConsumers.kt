package io.vlinx.image.analyzer.ir1.analysis

/** Native entry copies whose final consumer has a proven integral API contract. */
internal object NativeIntegralConsumers {
    fun infer(flow: NativeValueFlow, calls: Map<Long, Map<String, String>>): Map<String, String>? {
        val types = linkedMapOf<String, String>()
        // A complete 32-bit entry saved in the local frame can be lowered as
        // int even when optimization removes every subsequent use. This is a
        // native bit-width contract, not recovery of the Java descriptor.
        // Entry discovery independently rejects wider and pointer uses.
        val frame = NativeStackFrame(flow)
        for (insn in flow.instructions.values) {
            if (insn.op != "mov" || insn.args.size != 2) continue
            val destination = NativeValueFlow.memory(insn.args[0]) ?: continue
            if (destination.bytes != 4 || destination.base != "rsp" || destination.index != null) continue
            val address = frame.address(insn.address, insn.args[0]) ?: continue
            if (address >= 0 || NativeScalarEntry.width(insn.args[1]) != 4) continue
            val origin = NativeScalarEntry.origin(flow, insn.address, insn.args[1], 4)
                as? NativeValueFlow.Location.Register ?: continue
            types[origin.name] = "int"
        }
        // A full-width signed unary arithmetic consumer establishes an explicit
        // native long input even when its public formatter was completely inlined.
        // Copies alone, pointer arithmetic and values defined after calls do not.
        for (insn in flow.instructions.values) {
            if (insn.op != "neg" || insn.args.size != 1 || NativeScalarEntry.width(insn.args[0]) != 8) continue
            val source = NativeScalarEntry.origin(flow, insn.address, insn.args[0], 8) ?: continue
            val location = when (source) {
                is NativeValueFlow.Location.Register -> source.name
                is NativeValueFlow.Location.Stack -> "qword ptr [rsp + ${source.offset}]"
            }
            types[location] = "long"
        }
        // A full-width comparison consumes an integer bit pattern. Entry
        // discovery still rejects incompatible copies and pointer uses.
        for (insn in flow.instructions.values) {
            val operands = when {
                insn.op == "test" && insn.args.size == 2 && insn.args[0] == insn.args[1] -> listOf(insn.args[0])
                insn.op == "cmp" && insn.args.size == 2 -> insn.args
                else -> emptyList()
            }
            for (operand in operands) {
                if (NativeScalarEntry.width(operand) != 4) continue
                val origin = NativeScalarEntry.origin(flow, insn.address, operand, 4) ?: continue
                val location = when (origin) {
                    is NativeValueFlow.Location.Register -> origin.name
                    is NativeValueFlow.Location.Stack -> "dword ptr [rsp + ${origin.offset}]"
                }
                if (types.putIfAbsent(location, "int")?.let { it != "int" } == true) return null
            }
        }
        for ((at, arguments) in calls) for ((operand, type) in arguments) {
            if (type !in setOf("int", "long", "char")) continue
            val bytes = if (type == "long") 8 else 4
            val reg = NativeValueFlow.register(operand)
            val source = if (reg == null || bytes == 8) operand else
                if (reg.name in setOf("r8", "r9")) reg.name + "d" else "e" + reg.name.removePrefix("r")
            val origin = NativeScalarEntry.origin(flow, at, source, bytes) ?: continue
            val location = when (origin) {
                is NativeValueFlow.Location.Register -> origin.name
                is NativeValueFlow.Location.Stack -> "${if (bytes == 4) "dword" else "qword"} ptr [rsp + ${origin.offset}]"
            }
            // A native char is represented by its complete 32-bit ABI value.
            // Its consumer retains the narrowing char contract at the call.
            val nativeType = if (bytes == 4) "int" else "long"
            if (types.putIfAbsent(location, nativeType)?.let { it != nativeType } == true) return null
        }
        return types
    }
}
