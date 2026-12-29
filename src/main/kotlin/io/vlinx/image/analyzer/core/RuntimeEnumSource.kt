package io.vlinx.image.analyzer.core

/** Native anonymous enum types are nameable only through their enum declaration in Java. */
internal object RuntimeEnumSource {
    private val tokens = Regex("\"(?:\\\\.|[^\"\\\\])*\"|'(?:\\\\.|[^'\\\\])*'|//[^\\n]*|/\\*[\\s\\S]*?\\*/|[A-Za-z_$][A-Za-z0-9_$.]*")

    fun lower(code: String, aliases: Map<String, String>): String {
        if (aliases.isEmpty()) return code
        val names = aliases.keys.sortedByDescending { it.length }
        return tokens.replace(code) { match ->
            val text = match.value
            val name = names.firstOrNull { text == it || text.startsWith("$it.") }
            if (name == null) text else aliases.getValue(name) + text.removePrefix(name)
        }
    }
}
