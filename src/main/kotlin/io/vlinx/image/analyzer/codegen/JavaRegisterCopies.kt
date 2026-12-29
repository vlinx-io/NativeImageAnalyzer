package io.vlinx.image.analyzer.codegen

/** Remove unread register copies only along an uninterrupted Java path. */
internal object JavaRegisterCopies {
    fun remove(code: String, mentionedInFrozenBlocks: (String) -> Boolean, enclosingLoopStart: (List<String>, Int) -> Int): String {
        val lines = code.lines().toMutableList()
        val declPattern = Regex("""^\s*([\w.$]+(?:\[\])*)\s+(\w+)\s*=\s*(.+);\s*$""")
        val copyPattern = Regex("""^\s*(\w+)\s*=\s*(\w+);\s*$""")
        val numeric = setOf("int", "long", "short", "byte", "char", "float", "double", "boolean")
        val declType = HashMap<String, String>()
        for (l in lines) declPattern.find(l)?.let { declType.putIfAbsent(it.groupValues[2], it.groupValues[1]) }
        fun isReference(t: String?) = t != null && (t.endsWith("[]") || (t.isNotEmpty() && t[0].isUpperCase()))

        var i = 0
        while (i < lines.size) {
            val m = copyPattern.find(lines[i])
            if (m != null && numeric.contains(declType[m.groupValues[1]]) && isReference(declType[m.groupValues[2]])) {
                lines.removeAt(i); continue
            }
            i++
        }

        fun mentions(name: String, line: String) = Regex("\\b${Regex.escape(name)}\\b").containsMatchIn(line)
        fun writesOnly(name: String, line: String): Boolean {
            val t = line.trim()
            val eq = t.indexOf('=')
            if (eq < 0 || t.getOrNull(eq + 1) == '=' || t.getOrNull(eq - 1) in listOf('=', '!', '<', '>', '+', '-', '*', '/')) return false
            val lhs = t.substring(0, eq).trim()
            val rhs = t.substring(eq + 1)
            return (lhs == name || lhs.endsWith(" $name")) && !mentions(name, rhs)
        }

        i = 0
        while (i < lines.size) {
            val d = declPattern.find(lines[i])
            val c = if (d == null) copyPattern.find(lines[i]) else null
            val name = d?.groupValues?.get(2) ?: c?.groupValues?.get(1)
            val rhs = d?.groupValues?.get(3) ?: c?.groupValues?.get(2)
            if (name == null || rhs == null || rhs.contains("(") || mentions(name, rhs)) { i++; continue }
            var next = -1
            var blocked = false
            for (j in i + 1 until lines.size) {
                val t = lines[j].trim()
                if (t.startsWith("while") || t.startsWith("for") || t.startsWith("do") ||
                    t.contains('{') || t.contains('}') || t.startsWith("return") || t.startsWith("throw") ||
                    t == "continue;" || t == "break;") blocked = true
                if (mentions(name, lines[j])) { next = j; break }
            }
            // 循环体末尾的赋值, 下一轮从循环头开始读 —— "后面"要把所在循环的前半段也算上
            // (fibonacci2 去闸实测: `var87 = var72; var72 = var91` 这两句轮换就在循环末尾, 被当成没人读删掉)
            val loopStart = enclosingLoopStart(lines, i)
            val readInLoopBefore = loopStart >= 0 && (loopStart until i).any { mentions(name, lines[it]) }
            if (next < 0 && !lines.drop(i + 1).any { mentions(name, it) } && !readInLoopBefore && !mentionedInFrozenBlocks(name)) {
                // 后面再没提过：这次赋值谁也读不到
                lines.removeAt(i); continue
            }
            if (next >= 0 && readInLoopBefore) { i++; continue }
            if (next >= 0 && !blocked && writesOnly(name, lines[next])) {
                if (d != null && !declPattern.containsMatchIn(lines[next])) {
                    val ind = lines[next].takeWhile { it == ' ' }
                    lines[next] = ind + d.groupValues[1] + " " + lines[next].trim()
                }
                lines.removeAt(i); continue
            }
            i++
        }
        return lines.joinToString("\n")
    }

}
