package io.vlinx.image.analyzer.ir1.analysis

/** A machine read whose entire defining lifetime was replaced by lifted IR.
 * This is usable only when the IR no longer reads the register by name. */
internal object NativeHiddenRegisterRead {
    fun replaced(flow: NativeValueFlow, at: Long, register: String, represented: Set<Long>): Boolean {
        val location = NativeValueFlow.Location.Register(register)
        if (at !in flow.instructions) return false
        val sites = flow.reaching(at, location)
        return sites.isNotEmpty() && sites.all { site ->
            val insn = flow.instructions[site]
            insn != null && site !in represented && insn.op == "mov" &&
                NativeValueFlow.register(insn.args[0]) == location &&
                NativeScalarEntry.width(insn.args[0]) in setOf(4,8)
        }
    }
}
