package io.vlinx.image.analyzer.util


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-24
 * @version 1.0.0
 */

object StringUtils {

    /**
     * unEscapeString 的逆: 把源码里的转义序列(`\n`、`\"`、`\\` …)还原成字符。
     * IR1 的表达式解析器拿到的字符串字面量是 IR0 已经转义过的文本, 直接当值再包一层
     * StringInstanceInfo 会转义两次, 输出成 `"\\n"`(filewrite 实测)。
     */
    fun unescapeSequences(s: String): String {
        val sb = StringBuilder()
        var i = 0
        while (i < s.length) {
            val c = s[i]
            if (c == '\\' && i + 1 < s.length) {
                when (s[i + 1]) {
                    'n' -> sb.append('\n'); 't' -> sb.append('\t'); 'b' -> sb.append('\b'); 'r' -> sb.append('\r')
                    '\'' -> sb.append('\''); '"' -> sb.append('"'); '\\' -> sb.append('\\')
                    else -> { sb.append(c); i++; continue }
                }
                i += 2
                continue
            }
            sb.append(c); i++
        }
        return sb.toString()
    }

    fun unEscapeString(s: String): String? {
        val sb = StringBuilder()
        for (i in s.indices) when (s[i]) {
            '\n' -> sb.append("""\n""")
            '\t' -> sb.append("""\t""")
            '\b' -> sb.append("""\b""")
            '\r' -> sb.append("""\r""")
            '\'' -> sb.append("""\'""")
            '\"' -> sb.append("""\"""")
            '\\' -> sb.append("""\\""")
            else -> sb.append(s[i])
        }
        return sb.toString()
    }
}