package io.vlinx.image.analyzer.codegen

/** A successful array allocation proves its unchanged local int length is
 * nonnegative. Only unwrap such guards, preserving the surrounding method.
 */
internal object JavaArraySizeGuards {
    fun unwrap(code: String): String {
        val lines = code.lines().toMutableList()
        var syntax = JavaVoidReturns.syntaxOnly(code).lines()
        val guardPattern = Regex("""^(\s*)if\s*\(\s*(\w+)\s*>=\s*0\s*\)\s*\{$""")
        var index = 0
        while (index < lines.size) {
            val guard = guardPattern.matchEntire(syntax[index])
            if (guard == null) { index++; continue }
            val name = Regex.escape(guard.groupValues[2])
            val local = Regex("""(?:[,(]\s*(?:final\s+)?int\s+$name\s*[,)]|^\s*(?:final\s+)?int\s+$name\s*=)""")
            val boundary = (index - 1 downTo 0).firstOrNull { '{' in syntax[it] || '}' in syntax[it] } ?: 0
            if ((boundary until index).none { local.containsMatchIn(syntax[it]) }) { index++; continue }
            val allocation = Regex("""^\s*(?:[\w.$]+(?:\[\])+\s+)?\w+\s*=\s*new\s+[\w.$]+\s*\[\s*$name\s*](?:\s*\[[^]]*])*\s*;\s*$""")
            val write = Regex("""(?:\b$name\s*(?:(?:<<|>>>?|[+*/%&|^-])?=(?!=)|\+\+|--)|(?:\+\+|--)\s*\b$name\b)""")
            var proved = false
            for (previous in index - 1 downTo 0) {
                val text = syntax[previous]
                if ('{' in text || '}' in text || write.containsMatchIn(text)) break
                if (allocation.matches(text)) { proved = true; break }
            }
            if (!proved) { index++; continue }
            var depth = 0
            var close = -1
            scan@ for (line in index until syntax.size) for (char in syntax[line]) {
                if (char == '{') depth++
                if (char == '}' && --depth == 0) { close = line; break@scan }
            }
            // An else/finally clause or malformed block needs its own rewrite.
            if (close <= index || syntax[close].trim() != "}") { index++; continue }
            val indent = guard.groupValues[1]
            lines.removeAt(close)
            for (line in index + 1 until close) {
                if (lines[line].startsWith(indent + "    "))
                    lines[line] = indent + lines[line].removePrefix(indent + "    ")
            }
            lines.removeAt(index)
            syntax = JavaVoidReturns.syntaxOnly(lines.joinToString("\n")).lines()
        }
        return lines.joinToString("\n")
    }
}
