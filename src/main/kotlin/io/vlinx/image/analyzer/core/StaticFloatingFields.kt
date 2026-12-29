package io.vlinx.image.analyzer.core

/** Memory stores carry bits; integer-to-floating numeric conversions are explicit IR operations. */
internal object StaticFloatingFields {
    fun type(width: Int, floatingWidths: Set<Int>, previous: String? = null): String? {
        if (floatingWidths.isNotEmpty()) {
            if (floatingWidths != setOf(width)) return null
            return when (width) { 4 -> "float"; 8 -> "double"; else -> null }
        }
        // Preserve the existing integer storage view across narrower accesses.
        // Independent floating evidence above can replace that provisional view.
        if (previous != null) return previous
        return when (width) { 1 -> "byte"; 2 -> "short"; 4 -> "int"; 8 -> "long"; else -> null }
    }

    fun fromBits(text: String, type: String): String = when (type) {
        "float" -> "Float.intBitsToFloat($text)"
        "double" -> "Double.longBitsToDouble($text)"
        else -> error("not floating storage: $type")
    }
}
