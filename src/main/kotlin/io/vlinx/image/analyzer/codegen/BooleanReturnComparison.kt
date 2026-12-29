package io.vlinx.image.analyzer.codegen

/** Only names proven to hold boolean call results can lose the machine ABI's zero comparison. */
internal object BooleanReturnComparison {
    fun normalize(expression: String, booleanNames: Set<String>): String {
        if (booleanNames.isEmpty()) return expression
        val names = booleanNames.joinToString("|") { Regex.escape(it) }
        val pattern = Regex(""""(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|(?<![\w.])($names)\s*(==|!=)\s*0(?![\w.])|(?<![\w.])0\s*(==|!=)\s*($names)(?![\w.])""")
        return pattern.replace(expression) { match ->
            val before = expression.substring(0, match.range.first).trimEnd().lastOrNull()
            val after = expression.substring(match.range.last + 1).trimStart().firstOrNull()
            val wholeOperands = (before == null || before in "(&|?:,!") &&
                (after == null || after in ")&|?:;,}")
            when {
                !wholeOperands -> match.value
                match.groupValues[1].isNotEmpty() ->
                    (if (match.groupValues[2] == "==") "!" else "") + match.groupValues[1]
                match.groupValues[4].isNotEmpty() ->
                    (if (match.groupValues[3] == "==") "!" else "") + match.groupValues[4]
                else -> match.value
            }
        }
    }
}
