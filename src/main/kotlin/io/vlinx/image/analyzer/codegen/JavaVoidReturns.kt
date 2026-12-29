package io.vlinx.image.analyzer.codegen

/** Remove only void returns whose continuation is the end of the method. */
internal object JavaVoidReturns {
    internal fun syntaxOnly(code: String): String {
        val result = StringBuilder()
        var quote: Char? = null
        var escaped = false
        var lineComment = false
        var blockComment = false
        var i = 0
        while (i < code.length) {
            val c = code[i]
            val next = code.getOrNull(i + 1)
            when {
                lineComment -> { result.append(if (c == '\n') c else ' '); if (c == '\n') lineComment = false }
                blockComment -> {
                    result.append(if (c == '\n') c else ' ')
                    if (c == '*' && next == '/') { result.append(' '); i++; blockComment = false }
                }
                quote != null -> {
                    result.append(if (c == '\n') c else ' ')
                    if (escaped) escaped = false
                    else if (c == '\\') escaped = true
                    else if (c == quote) quote = null
                }
                c == '/' && next == '/' -> { lineComment = true; result.append("  "); i++ }
                c == '/' && next == '*' -> { blockComment = true; result.append("  "); i++ }
                c == '\"' || c == '\'' -> { quote = c; result.append(' ') }
                else -> result.append(c)
            }
            i++
        }
        return result.toString()
    }

    fun remove(code: String): String {
        val lines = code.lines().toMutableList()
        val syntax = syntaxOnly(code).lines().toMutableList()

        // openIdx 这一行形如 `} else {`: 起始的 `}` 关的是上一个块, 从这行的第一个 `{` 开始数
        fun matchingClose(openIdx: Int): Int {
            var depth = 0
            for (i in openIdx until lines.size) {
                val text = if (i == openIdx) syntax[i].substring(syntax[i].indexOf('{').coerceAtLeast(0)) else syntax[i]
                for (c in text) {
                    if (c == '{') depth++
                    else if (c == '}') {
                        depth--
                        if (depth == 0) return i
                    }
                }
            }
            return lines.size - 1
        }

        fun redundantAt(returnIdx: Int): Boolean {
            // Reaching the end of a loop body executes its back edge, not the
            // end of the method. Keep returns nested in for/while/do blocks.
            val scopes = ArrayDeque<Boolean>()
            for (line in syntax.take(returnIdx)) {
                val text = line.trim()
                for (c in text) {
                    if (c == '}') { if (scopes.isNotEmpty()) scopes.removeLast() }
                    if (c == '{') scopes.addLast(Regex("""\b(for|while|do)\b""").containsMatchIn(text))
                }
            }
            if (scopes.any { it }) return false
            var i = returnIdx + 1
            while (i < lines.size) {
                val t = lines[i].trim()
                when {
                    t.isEmpty() || t.startsWith("//") -> i++
                    t == "}" -> i++
                    t.startsWith("} else") || t.startsWith("} catch") || t.startsWith("} finally") ->
                        i = matchingClose(i) + 1   // 另一条路/收尾块，跳过整段
                    t.startsWith("} while") -> return false  // 在循环里，下一轮还会执行
                    else -> return false
                }
            }
            return true
        }

        for (i in lines.indices.reversed()) {
            if (lines[i].trim() != "return;") continue
            if (redundantAt(i)) { lines.removeAt(i); syntax.removeAt(i) }
        }
        return lines.joinToString("\n")
    }

}
