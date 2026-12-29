package io.vlinx.image.analyzer.codegen

/** Rendering only: the optional read and its default are proved on native CFG
 * edges by NativeOptionalArrayInput. Never infer a default from Java text. */
internal object JavaOptionalInputs {
    fun defaultZero(statement: String): String {
        val call = Regex("""(?:java\.lang\.)?Integer\.(?:parseInt|valueOf)\(""").find(statement)
            ?: error("Proved optional parsing call has no rendered invocation")
        val prefix = statement.substring(0, call.range.first)
        check(prefix.matches(Regex("""(?:int|long|Integer|var)\s+\w+\s*=\s*"""))) {
            "Proved optional parsing result has no captured declaration"
        }
        return prefix + "(args.length == 0 ? 0 : " + statement.substring(call.range.first) + ")"
    }

    private fun unwrapPresenceGuard(code: String, index: Int): String {
        // Native proof establishes that an absent input executes the same
        // dereference/handler. Remove only a sole, outer presence wrapper;
        // retain the reconstructed try body and catch body verbatim.
        val opaque = Regex(""""(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|//[^\n]*|/\*[\s\S]*?\*/""")
        val masked = opaque.replace(code) { " ".repeat(it.value.length) }
        val signature = Regex("""public\s+static\s+void\s+main\s*\([^)]*\)(?:\s+throws\s+[^\{]+)?\s*\{""").find(masked)
            ?: error("Optional main input has no main declaration")
        val start = signature.range.last + 1
        val presence = if (index == 0) "(?:!=\\s*0|>\\s*0|>=\\s*1)"
            else "(?:>\\s*$index|>=\\s*${index + 1})"
        val guard = Regex("""\s*if\s*\(args\.length\s*$presence\)\s*\{""").find(masked, start)
        if (guard == null || guard.range.first != start) return code
        var depth = 1
        var close = guard.range.last + 1
        while (close < masked.length && depth > 0) {
            when (masked[close]) { '{' -> depth++; '}' -> depth-- }
            close++
        }
        check(depth == 0 && masked.substring(close).trim() == "}") {
            "Optional input presence guard is not the sole main body"
        }
        val body = code.substring(guard.range.last + 1, close - 1)
        check(masked.substring(guard.range.last + 1, close - 1).trimStart().startsWith("try {")) {
            "Optional input presence guard has no reconstructed exception region"
        }
        return code.substring(0, start) + body + code.substring(close)
    }

    fun nullableString(code: String, read: Long, index: Int = 0): String {
        require(index >= 0 && index < Int.MAX_VALUE)
        val element = "args[$index]"
        val local = "nativeOptionalString${read.toString(16)}"
        // Strings and comments are copied as opaque tokens, including any text
        // that happens to spell the array expression. Only actual array expressions change.
        val tokens = Regex(""""(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|//[^\n]*|/\*[\s\S]*?\*/|\bargs\[$index\]""")
        var replacements = 0
        val replaced = tokens.replace(unwrapPresenceGuard(code, index)) { match ->
            if (match.value == element) { replacements++; local } else match.value
        }
        check(replacements > 0) { "Proved optional String read was not rendered" }
        val signature = Regex("""public\s+static\s+void\s+main\s*\([^)]*\)(?:\s+throws\s+[^\{]+)?\s*\{""").find(replaced)
            ?: error("Optional main input has no main declaration")
        val end = signature.range.last + 1
        val absent = if (index == 0) "args.length == 0" else "args.length <= $index"
        return replaced.substring(0, end) + "\n    String $local = $absent ? null : $element;" + replaced.substring(end)
    }
}
