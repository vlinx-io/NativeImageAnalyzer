package io.vlinx.image.analyzer.ir1.analysis

/** Prove that replacing a concrete receiver by a stateless callable cannot
 * discard a capture. Implicit call arguments and partial writes are uses too. */
internal object NativeEntryUnused {
    fun prove(flow: NativeValueFlow, register: String): Boolean {
        for (i in flow.instructions.values) {
            if (Long.MIN_VALUE !in flow.reaching(i.address, NativeValueFlow.Location.Register(register))) continue
            val effect = InsnWriteEffects.of(i.mnemonic, i.operands, false) ?: return false
            val zero = i.op in setOf("xor", "sub") && i.args.size == 2 && i.args[0] == i.args[1] &&
                NativeScalarEntry.width(i.args[0]) in setOf(4, 8)
            if (zero) continue
            if (register in effect.reads || i.op == "call") return false
            val destination = i.args.firstOrNull()?.let(NativeValueFlow::register)?.name
            if (destination == register && register in effect.writes &&
                (NativeScalarEntry.width(i.args.first()) !in setOf(4, 8) || i.op !in setOf("mov", "movabs", "lea"))) return false
        }
        return true
    }
}
