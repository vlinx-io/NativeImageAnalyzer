package io.vlinx.image.analyzer.ir1.analysis

/** Interpret a CMP32 literal in the signed domain selected by its branch.
 * Unsigned branches and wider operands require different lowering. */
internal object NativeComparisonLiteral {
    fun signed(branch: String, operand: String, value: Any?): Any? {
        if (branch !in setOf("je", "jz", "jne", "jnz", "jg", "jnle", "jge", "jnl", "jl", "jnge", "jle", "jng") ||
            NativeScalarEntry.width(operand) != 4) return value
        val number = NativeValueFlow.number(value.toString()) ?: return value
        // Positive values already have the correct signed meaning. Preserve
        // their representation: hex literals can still carry reference identity
        // into subsequent heap/string proofs.
        return if (number in 0..Int.MAX_VALUE.toLong()) value else number.toInt()
    }
}
