package io.vlinx.image.analyzer.codegen

/** 分割调用实参，保留字面量原文；括号只在字面量之外参与分隔判断。 */
internal fun splitCallArguments(argsStr: String, trackBrackets: Boolean = false): List<String> {
    val result = mutableListOf<String>()
    var parenDepth = 0
    var bracketDepth = 0
    var start = 0
    var quote: Char? = null
    var escaped = false
    for (i in argsStr.indices) {
        val ch = argsStr[i]
        // 字面量内部的逗号和括号不是语法分隔符；反斜杠只转义紧随其后的字符。
        if (quote != null) {
            if (escaped) escaped = false
            else if (ch == '\\') escaped = true
            else if (ch == quote) quote = null
            continue
        }
        if (ch == '"' || ch == '\'') {
            quote = ch
            continue
        }
        when (ch) {
            '(' -> parenDepth++
            ')' -> parenDepth--
            '[' -> {
                // JVM 数组类型描述符 [L, [B, [I, [J, [D, [F, [C, [S, [Z 不是语法括号
                // 只有语法括号 (如 f[8], arr[i]) 才计入嵌套深度
                val nextChar = if (i + 1 < argsStr.length) argsStr[i + 1] else ' '
                if (trackBrackets && nextChar !in "LBIJDFCSZ") {
                    bracketDepth++
                }
            }
            ']' -> if (bracketDepth > 0) bracketDepth--
            ',' -> if (parenDepth == 0 && bracketDepth == 0) {
                result.add(argsStr.substring(start, i))
                start = i + 1
            }
        }
    }
    if (start < argsStr.length) {
        result.add(argsStr.substring(start))
    }
    return result
}
