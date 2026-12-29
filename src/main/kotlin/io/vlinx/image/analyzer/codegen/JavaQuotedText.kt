package io.vlinx.image.analyzer.codegen

/** Protect string/character literal contents during identifier rewrites. */
internal object JavaQuotedText {
    data class Masked(val text: String, val literals: Map<String, String>) {
        fun restore(rewritten: String): String = literals.entries.fold(rewritten) { text, (key, value) -> text.replace(key, value) }
    }
    fun mask(text: String): Masked {
        var prefix = "\u0001LITERAL_"
        while (prefix in text) prefix += "_"
        val output = StringBuilder(); val literals = linkedMapOf<String, String>()
        var at = 0
        while (at < text.length) {
            val quote = text[at]
            if (quote != '\"' && quote != '\'') { output.append(quote); at++; continue }
            val start = at++
            while (at < text.length) {
                val ch = text[at++]
                if (ch == '\\' && at < text.length) at++ else if (ch == quote) break
            }
            val key = "$prefix${literals.size}\u0001"
            literals[key] = text.substring(start, at)
            output.append(key)
        }
        return Masked(output.toString(), literals)
    }
}
