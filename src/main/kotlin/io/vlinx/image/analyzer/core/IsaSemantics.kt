package io.vlinx.image.analyzer.core

/** Architecture-neutral instruction lifting contract for [SsaBuilder]. */
interface IsaSemantics {
    val abi: TargetAbi
    fun effects(insn: X86Semantics.Insn, callTarget: (Long) -> Boolean = { true }, terminating: Boolean = false): List<Effect>
}
