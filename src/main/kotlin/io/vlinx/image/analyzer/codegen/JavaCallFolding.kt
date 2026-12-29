package io.vlinx.image.analyzer.codegen

/** Keep the evaluation order of captured calls while folding adjacent single uses. */
internal object JavaCallFolding {
    fun fold(input: List<String>, dead: String): MutableList<String> {
        var lines = input.toMutableList()
        val DEAD = dead
    // 匹配 "type retN = callExpr;" 定义行
    val retDefPattern = Regex("""^(\s+)(?:int|long|double|float|boolean|String|char|byte|short|var)\s+(ret\d+)\s*=\s*(.+);$""")
    var foldChanged = true
    var foldMaxIter = 10
    while (foldChanged && foldMaxIter-- > 0) {
        foldChanged = false
        var i = 0
        while (i < lines.size) {
            val line = lines[i]
            if (line == DEAD) { i++; continue }
            val m = retDefPattern.find(line)
            if (m == null) { i++; continue }
            val retVar = m.groupValues[2]       // e.g. "ret1"
            val callExpr = m.groupValues[3]     // e.g. "Class.getFields(son1)"
            // RHS 必须包含函数调用 (有括号), 排除纯赋值
            if (!callExpr.contains("(") || !callExpr.contains(")")) { i++; continue }
            // 检查 retVar 在后续代码中仅使用一次且未被重赋值
            val varRef = Regex("\\b${Regex.escape(retVar)}\\b")
            var useCount = 0
            var useLineIdx = -1
            var reassigned = false
            for (j in (i + 1) until lines.size) {
                val ln = lines[j]
                if (ln == DEAD) continue
                if (!varRef.containsMatchIn(ln)) continue
                // 检查是否是重赋值
                val trimmed = ln.trimStart()
                if (trimmed.startsWith("$retVar ") && trimmed.contains("=") && !trimmed.contains("==")) {
                    reassigned = true
                    break
                }
                val count = varRef.findAll(ln).count()
                useCount += count
                if (useCount == 1) useLineIdx = j
                if (useCount > 1) break
            }
            if (reassigned || useCount != 1 || useLineIdx < 0) { i++; continue }
            // 使用行必须包含函数调用 (不能折叠进 if 条件、循环条件等)
            val useLine = lines[useLineIdx].trim()
            if (!useLine.contains("(") || !useLine.contains(")")) { i++; continue }
            // Calls may throw or mutate state. Moving across even a local
            // initializer changes evaluation order; fold only adjacent work.
            if (((i + 1) until useLineIdx).any {
                    lines[it] != DEAD && lines[it].isNotBlank()
                }) { i++; continue }
            // 执行内联: 将使用行中的 retVar 替换为 callExpr
            lines[useLineIdx] = varRef.replace(lines[useLineIdx]) { callExpr }
            // 如果使用行变成了 "type retM = outerCall(innerCall(...));" 保持
            // 如果使用行是 "retVarOrVoid = " 形式, 也保持
            lines[i] = DEAD
            foldChanged = true
            i++
        }
        lines = lines.filter { it != DEAD }.toMutableList()
    }
        return lines
    }
}
