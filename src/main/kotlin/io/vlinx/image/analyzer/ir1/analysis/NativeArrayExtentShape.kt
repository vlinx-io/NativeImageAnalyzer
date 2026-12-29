package io.vlinx.image.analyzer.ir1.analysis

/** Exact allocation-size expressions for a nonnegative Java int length. */
internal object NativeArrayExtentShape {
    fun prove(flow: NativeValueFlow, before: Long, operand: String, elementBytes: Int,
              sameLength: (Long, String) -> Boolean): Boolean {
        if (elementBytes !in setOf(1, 2, 4, 8)) return false
        val scalar = NativeScalarFlow(flow)
        fun root(at: Long, value: String): NativeValueFlow.Instruction? =
            scalar.wordDefinitions(at, value)?.singleOrNull()?.let { flow.instructions[it.address] }
        fun widened(at: Long, value: String): Boolean {
            val i = root(at, value) ?: return false
            return i.op == "mov" && NativeScalarEntry.width(i.args[0]) == 4 &&
                NativeScalarEntry.width(i.args[1]) == 4 && sameLength(i.address, i.args[1])
        }
        val last = root(before, operand) ?: return false
        // Eight-byte elements need no padding: 8 + unsigned(length) * 8.
        if (elementBytes == 8 && last.op == "lea" && NativeScalarEntry.width(last.args[0]) == 8) {
            val expr = last.args[1].replace(" ", "").lowercase()
            val m = Regex("\\[([a-z0-9]+)\\*8\\+(8|0x8)\\]").matchEntire(expr) ?: return false
            val reg = m.groupValues[1]
            return NativeScalarEntry.width(reg) == 8 && widened(last.address, reg)
        }
        if (last.op != "and" || NativeScalarEntry.width(last.args[0]) != 8 || NativeValueFlow.number(last.args[1]) != -8L) return false
        val pad = root(last.address, last.args[0]) ?: return false
        if (pad.op != "lea" || NativeScalarEntry.width(pad.args[0]) != 8) return false
        val m = NativeValueFlow.memory(pad.args[1]) ?: return false
        if (m.index != null || m.offset != 15L) return false
        if (elementBytes == 1) return widened(pad.address, m.base)
        val scale = root(pad.address, m.base) ?: return false
        return scale.op == "shl" && NativeScalarEntry.width(scale.args[0]) == 8 &&
            NativeValueFlow.number(scale.args[1]) == Integer.numberOfTrailingZeros(elementBytes).toLong() &&
            widened(scale.address, scale.args[0])
    }
}
