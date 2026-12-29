package io.vlinx.image.analyzer.ir1.analysis

/** A full 64-bit native word; 32-bit writes zero-extend, partial writes reject. */
internal object NativeWordConstant {
    fun value(flow: NativeValueFlow, before: Long, operand: String): Long? {
        val roots = NativeScalarFlow(flow).wordDefinitions(before, operand) ?: return null
        val values = roots.map { root ->
            val i = flow.instructions[root.address] ?: return null
            val width = NativeScalarEntry.width(i.args[0]) ?: return null
            if (width !in setOf(4, 8)) return null
            val value = when {
                i.op in setOf("mov", "movabs") -> NativeValueFlow.number(i.args.last()) ?: return null
                i.op == "xor" && i.args[0] == i.args[1] -> 0L
                else -> return null
            }
            if (width == 4) value and 0xffffffffL else value
        }
        return values.distinct().singleOrNull()
    }
}
