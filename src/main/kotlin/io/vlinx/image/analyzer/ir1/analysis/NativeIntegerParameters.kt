package io.vlinx.image.analyzer.ir1.analysis

/** Recover an explicit native integer ABI, not erased Java source descriptors.
 * Require every observed entry use to consume the complete 32-bit register as
 * integer arithmetic. Copies, pointers, narrow accesses and unknown uses need
 * a separate type proof and deliberately do not qualify here.
 */
internal object NativeIntegerParameters {
    private val registers = mapOf("rdi" to "edi", "rsi" to "esi", "rdx" to "edx",
        "rcx" to "ecx", "r8" to "r8d", "r9" to "r9d")
    private val arithmetic = setOf("imul", "add", "sub", "and", "or", "xor", "neg", "not")

    private fun reads(insn: NativeValueFlow.Instruction): List<String>? {
        val effect = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
        if (insn.op in setOf("xor", "sub") && insn.args.size == 2 && insn.args[0] == insn.args[1]) return emptyList()
        // InsnWriteEffects primarily models definitions; two-operand arithmetic
        // also consumes its destination, unlike mov or three-operand imul.
        val destination = if (insn.op in arithmetic && (insn.op != "imul" || insn.args.size == 2))
            NativeValueFlow.register(insn.args.first())?.name else null
        return effect.reads + listOfNotNull(destination)
    }

    fun discover(flow: NativeValueFlow): Map<String, String>? {
        val used = linkedSetOf<String>()
        for (insn in flow.instructions.values) for (register in reads(insn) ?: return null) {
            if (Long.MIN_VALUE !in flow.reaching(insn.address, NativeValueFlow.Location.Register(register))) continue
            if (register.startsWith("xmm")) return null
            if (register in registers) used.add(register)
        }
        return infer(flow, registers.keys.filter { it in used })
    }

    fun supportsLocations(locations: List<String>): Boolean = locations.all { it in registers }

    fun infer(flow: NativeValueFlow, parameters: List<String>): Map<String, String>? {
        if (parameters.isEmpty() || parameters.distinct().size != parameters.size ||
            parameters.any { it !in registers }) return null
        for (register in parameters) {
            var used = false
            for (insn in flow.instructions.values) {
                val reads = reads(insn) ?: return null
                if (register !in reads || Long.MIN_VALUE !in
                    flow.reaching(insn.address, NativeValueFlow.Location.Register(register))) continue
                if (insn.op !in arithmetic || insn.args.firstOrNull() !in registers.values ||
                    registers.getValue(register) !in insn.args || insn.args.any { '[' in it }) return null
                used = true
            }
            if (!used) return null
        }
        return parameters.associateWith { "int" }
    }
}
