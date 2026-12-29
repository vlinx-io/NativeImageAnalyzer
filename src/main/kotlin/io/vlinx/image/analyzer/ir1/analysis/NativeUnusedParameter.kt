package io.vlinx.image.analyzer.ir1.analysis

/** A candidate ABI argument must be overwritten before any native use, including calls. */
internal object NativeUnusedParameter {
    fun prove(flow: NativeValueFlow, register: String): Boolean {
        val location = NativeValueFlow.Location.Register(register)
        return flow.instructions.values.none { insn ->
            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return false
            (register in effects.reads || insn.op == "call") && Long.MIN_VALUE in flow.reaching(insn.address, location)
        }
    }
}
