package io.vlinx.image.analyzer.ir1.analysis

/** Scalar floating entry arguments whose native uses agree on float versus double.
 * Stack arguments additionally require a single proven frame position and no
 * intervening definition. Integral inputs require a separate typed-consumer proof.
 */
internal object NativeFloatingParameters {
    private val general = setOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
    private val scalar = mapOf("movss" to "float", "addss" to "float", "subss" to "float",
        "mulss" to "float", "divss" to "float", "ucomiss" to "float", "comiss" to "float",
        "movsd" to "double", "addsd" to "double", "subsd" to "double", "mulsd" to "double",
        "divsd" to "double", "ucomisd" to "double", "comisd" to "double")

    fun discover(flow: NativeValueFlow, implicitCalls: Map<Long, Map<String, String>> = emptyMap(),
                 integralEntries: Map<String, String> = emptyMap()): Map<String, String>? {
        val frame = NativeStackFrame(flow)
        val types = HashMap<String, String>()
        data class Slot(val physical: Long, val type: String)
        val slots = sortedMapOf<Long, Slot>()
        val framePositions = linkedSetOf<Long>()
        for (insn in flow.instructions.values) {
            for ((operand, type) in implicitCalls[insn.address].orEmpty()) {
                val register = NativeValueFlow.register(operand)?.name ?: continue
                if (Long.MIN_VALUE !in flow.reaching(insn.address, NativeValueFlow.Location.Register(register))) continue
                val nativeType = if (type == "char") "int" else type
                if (register in general) {
                    if (integralEntries[register] != nativeType) return null
                } else if (!register.startsWith("xmm") || type !in setOf("float", "double")) return null
                if (types.putIfAbsent(register, nativeType)?.let { it != nativeType } == true) return null
            }
            val effect = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
            val zero = insn.op in setOf("xor", "sub") && insn.args.size == 2 && insn.args[0] == insn.args[1]
            val reads = (if (zero) emptyList() else effect.reads).toMutableSet()
            val destination = NativeValueFlow.register(insn.args.firstOrNull().orEmpty())?.name
            // Include destructive arithmetic destinations. Over-approximate
            // unfamiliar instructions rather than silently omit an argument.
            if (!zero && destination != null && insn.op !in setOf("mov", "movabs", "movzx", "movsx", "movsxd", "lea", "pop", "call", "movss", "movsd", "vmovss", "vmovsd") && !insn.op.startsWith("set")) reads.add(destination)
            for (register in reads) {
                if (register !in general && !register.startsWith("xmm")) continue
                if (Long.MIN_VALUE !in flow.reaching(insn.address, NativeValueFlow.Location.Register(register))) continue
                if (register in general) {
                    val type = integralEntries[register] ?: return null
                    val operands = insn.args.filter { NativeValueFlow.register(it)?.name == register }
                    if (operands.isEmpty() || operands.any { NativeScalarEntry.width(it) != if (type == "int") 4 else 8 } ||
                        insn.args.any { NativeValueFlow.memory(it)?.let { m -> m.base == register || m.index == register } == true }) return null
                    types[register] = type
                    continue
                }
                val index = register.removePrefix("xmm").toIntOrNull() ?: return null
                if (index !in 0..7) return null
                if (insn.args.size != 2) return null
                val type = scalar[insn.op.removePrefix("v")] ?: return null
                if (types.putIfAbsent(register, type)?.let { it != type } == true) return null
            }
            // Stack offsets in IR0 are physical offsets from the active frame.
            // Order parameters by their entry-relative ABI positions, and bind
            // only when all memory accesses use the same physical frame view.
            for (operand in insn.args) {
                val memory = NativeValueFlow.memory(operand) ?: continue
                if (memory.base != "rsp") continue
                val address = frame.address(insn.address, operand) ?: return null
                if (memory.bytes > 0) framePositions.add(address - memory.offset)
                if (address < 16) continue
                if (memory.index != null || operand != insn.args.last()) return null
                val type = when (insn.op.removePrefix("v")) {
                    "movss", "movsd" -> scalar.getValue(insn.op.removePrefix("v"))
                    "mov" -> integralEntries["${if (memory.bytes == 4) "dword" else "qword"} ptr [rsp + ${memory.offset}]"] ?: return null
                    else -> return null
                }
                if (memory.bytes != if (type in setOf("float", "int")) 4 else 8) return null
                val definitions = flow.reaching(insn.address, NativeValueFlow.Location.Stack(memory.offset, memory.bytes))
                if (definitions.any { at -> at != Long.MIN_VALUE && flow.instructions[at]?.let { definition ->
                    "rsp" !in InsnWriteEffects.of(definition.mnemonic, definition.operands, false)!!.writes &&
                        definition.op !in setOf("push", "pop", "pushfq", "popfq")
                } != false }) return null
                val slot = Slot(memory.offset, type)
                if (slots.putIfAbsent(address, slot)?.let { it != slot } == true) return null
            }
        }
        if (types.isEmpty() && slots.isEmpty()) return null
        if (slots.isNotEmpty() && framePositions.size != 1) return null
        val result = linkedMapOf<String, String>()
        for (register in general) types[register]?.let { result[register] = it }
        result.putAll(types.filterKeys { it.startsWith("xmm") }.toSortedMap(compareBy { it.removePrefix("xmm").toInt() }))
        for (slot in slots.values) result["${if (slot.type in setOf("float", "int")) "dword" else "qword"} ptr [rsp + ${slot.physical}]"] = slot.type
        return result
    }
}
