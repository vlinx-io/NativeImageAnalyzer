package io.vlinx.image.analyzer.codegen

/** A String switch immediately rechecks the same receiver for null and its
 * hash. An unused preceding hash capture is redundant only at that boundary. */
internal object JavaStringSwitchHash {
    fun removeRedundantCapture(code: String): String {
        val lines = code.lines().toMutableList()
        val capture = Regex("""^\s*int\s+(\w+)\s*=\s*(\w+(?:\[\d+])?)\.hashCode\(\);\s*$""")
        for (i in lines.indices.reversed()) {
            val m = capture.matchEntire(lines[i]) ?: continue
            val next = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() } ?: continue
            if (lines[next].trim().replace(" ", "") != "switch(${m.groupValues[2]}){") continue
            if ((i + 1 until lines.size).any { m.groupValues[1] in JavaVariableReads.inLine(lines[it]) }) continue
            lines.removeAt(i)
        }
        return lines.joinToString("\n")
    }
}
