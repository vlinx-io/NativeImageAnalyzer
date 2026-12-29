package io.vlinx.image.analyzer.ir1.analysis

/** Array-only native entry signatures established at every analyzed call site.
 * This is a lowered ABI, not recovery of the original source descriptor.
 */
internal object NativeReferenceParameters {
    private val general = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
    data class CallSite(val flow: NativeValueFlow, val address: Long)

    private fun reads(insn: NativeValueFlow.Instruction): Set<String>? {
        val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
        if (insn.op in setOf("xor", "sub") && insn.args.size == 2 && insn.args[0] == insn.args[1]) return emptySet()
        val destination = NativeValueFlow.register(insn.args.firstOrNull().orEmpty())?.name
        return effects.reads.toSet() + if (destination != null && insn.op !in setOf(
                "mov", "movabs", "movzx", "movsx", "movsxd", "lea", "pop", "call", "movss", "movsd") &&
            !insn.op.startsWith("set")) setOf(destination) else emptySet()
    }

    /** A result-consuming caller requires separate return-value reconstruction. */
    fun resultUnused(site: CallSite): Boolean = site.flow.instructions.values.none { insn ->
        site.address in site.flow.reaching(insn.address, NativeValueFlow.Location.Register("rax")) &&
            (insn.op == "ret" || "rax" in (reads(insn) ?: return false))
    }

    fun discover(flow: NativeValueFlow, sites: List<CallSite>, returnedType: (Long) -> String?,
                 noEntryArguments: (Long) -> Boolean): Map<String, String>? {
        if (sites.isEmpty() || sites.any { !resultUnused(it) }) return null
        val frame = NativeStackFrame(flow)
        val used = linkedSetOf<String>()
        for (insn in flow.instructions.values) {
            if (insn.op.startsWith("j")) {
                val target = NativeValueFlow.number(insn.args.first()) ?: return null
                if (target !in flow.instructions && !noEntryArguments(target)) return null
            }
            // Unknown implicit arguments cannot be omitted from a signature.
            if (insn.op == "call" && insn.address !in flow.terminatingCalls &&
                NativeValueFlow.number(insn.args.first())?.let(noEntryArguments) != true) return null
            for (operand in insn.args) {
                val memory = NativeValueFlow.memory(operand) ?: continue
                if (memory.base == "rsp" && (frame.address(insn.address, operand) ?: return null) >= 16) return null
            }
            for (register in reads(insn) ?: return null) {
                if (Long.MIN_VALUE !in flow.reaching(insn.address, NativeValueFlow.Location.Register(register))) continue
                if (register.startsWith("xmm")) return null
                if (register !in general) continue
                // Reference copies must retain all pointer bits. Memory operands
                // use a full address register and are checked at the caller too.
                if (insn.args.any { NativeValueFlow.register(it)?.name == register && NativeScalarEntry.width(it) != 8 }) return null
                used.add(register)
            }
        }
        if (used.isEmpty()) return null
        val result = linkedMapOf<String, String>()
        for (register in general.filter { it in used }) {
            val types = linkedSetOf<String>()
            for (site in sites) {
                val pointer = site.flow.pointer(site.address, NativeValueFlow.Location.Register(register)) ?: return null
                if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS || pointer.origins.isEmpty()) return null
                for (origin in pointer.origins) {
                    val call = origin as? NativeValueFlow.Origin.Call ?: return null
                    val type = call.target?.let(returnedType)?.takeIf { it.startsWith("[") } ?: return null
                    types.add(type)
                }
            }
            result[register] = types.singleOrNull() ?: return null
        }
        return result
    }
}
