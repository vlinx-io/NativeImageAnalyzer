package io.vlinx.image.analyzer.codegen

/** The private decimal formatter is a fresh scratch object inside these public
 * wrappers. Only a matching native inline chain establishes this equivalence.
 */
internal object FloatingDecimalConversion {
    fun publicCall(symbol: String, frames: List<String>, receiver: String): String? {
        val owner = symbol.substringBeforeLast('.', "")
        val wrapper = when (owner) {
            "jdk.internal.math.FloatToDecimal" -> "java.lang.Float"
            "jdk.internal.math.DoubleToDecimal" -> "java.lang.Double"
            else -> return null
        }
        if (symbol != "$owner.toDecimalString" ||
            !Regex("Class\\{" + Regex.escape(owner) + "}_\\d+").matches(receiver)) return null
        if (frames.zipWithNext().none { (inner, outer) -> inner == "$owner.toString" && outer == "$wrapper.toString" }) return null
        return "$wrapper.toString"
    }

    /** No reference to the scratch byte array may leave the wrapper's receiver.
     * This does not classify arbitrary local arrays or user-owned array stores.
     */
    fun scratchWrites(receiver: String, statements: List<String>): Set<Int> {
        val field = Regex(Regex.escape(receiver) + "\\.f_\\d+\\s*=\\s*(Class\\{\\[B}_\\d+)")
        val arrays = statements.mapNotNull { field.matchEntire(it)?.groupValues?.get(1) }.toSet()
        val result = linkedSetOf<Int>()
        for (array in arrays) {
            val initialization = Regex(Regex.escape(array) + "(?:\\.length|\\[\\d+])\\s*=\\s*\\d+")
            val uses = statements.indices.filter { array in statements[it] }
            if (uses.any { i -> !initialization.matches(statements[i]) && field.matchEntire(statements[i])?.groupValues?.get(1) != array }) continue
            result.addAll(uses)
        }
        return result
    }
}
