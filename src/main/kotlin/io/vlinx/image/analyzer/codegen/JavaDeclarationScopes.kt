package io.vlinx.image.analyzer.codegen

/** Preserve declarations when native live ranges span nested Java scopes. */
internal object JavaDeclarationScopes {
    fun hoist(code: String, splitSiblingScopes: Boolean = false): String {
        val lines = code.lines().toMutableList()
        val declPattern = Regex("""^(\s*)([\w.$]+(?:\[\])*)\s+(\w+)\s*=\s*(.+);\s*$""")
        val numeric = setOf("int", "long", "short", "byte", "char", "float", "double")
        var i = 0
        while (i < lines.size) {
            val m = declPattern.find(lines[i])
            if (m == null) { i++; continue }
            val name = m.groupValues[3]
            val type = m.groupValues[2]
            val word = Regex("\\b${Regex.escape(name)}\\b")
            var depth = 0
            var blockEnd = -1
            scopeEnd@ for (j in i until lines.size) {
                for (c in lines[j]) {
                    if (c == '{') depth++ else if (c == '}') depth--
                    if (splitSiblingScopes && depth < 0) { blockEnd = j; break@scopeEnd }
                }
                if (depth < 0) { blockEnd = j; break }
            }
            if (blockEnd < 0) { i++; continue }
            if ((blockEnd + 1 until lines.size).none { word.containsMatchIn(lines[it]) }) { i++; continue }
            var headerIdx = -1
            var d = 0
            scopeStart@ for (j in i - 1 downTo 0) {
                for (c in lines[j].reversed()) {
                    if (c == '}') d++ else if (c == '{') d--
                    if (splitSiblingScopes && d < 0) { headerIdx = j; break@scopeStart }
                }
                if (d < 0) { headerIdx = j; break }
            }
            if (headerIdx < 0) { i++; continue }
            // A combined `} else {` line opens the sibling arm, but inserting
            // before that line would put the declaration in the preceding arm.
            // Move to the start of the entire conditional chain instead.
            while (lines[headerIdx].trimStart().startsWith("}")) {
                var nesting = 1
                var previous = -1
                previousBlock@ for (j in headerIdx - 1 downTo 0) {
                    for (ch in JavaQuotedText.mask(lines[j]).text.substringBefore("//").reversed()) {
                        if (ch == '}') nesting++ else if (ch == '{') nesting--
                        if (nesting == 0) { previous = j; break@previousBlock }
                    }
                }
                if (previous < 0) break
                headerIdx = previous
            }
            val default = when {
                type == "boolean" -> "false"
                numeric.contains(type) -> "0"
                else -> "null"
            }
            val outerIndent = lines[headerIdx].takeWhile { it == ' ' }
            lines[i] = m.groupValues[1] + name + " = " + m.groupValues[4] + ";"
            lines.add(headerIdx, "$outerIndent$type $name = $default;")
            i = headerIdx
        }
        return lines.joinToString("\n")
    }

    /** Frozen loop bodies become visible only after ordinary scope repair.
     * Move a unique declaration to the common enclosing block of earlier uses,
     * leaving its initialization at its original execution point. */
    fun hoistEarlierUses(code: String): String {
        val lines = code.lines().toMutableList()
        val declaration = Regex("""^(\s*)([\w.$]+(?:\[\])*)\s+(\w+)\s*=\s*(.+);\s*$""")
        val matches = lines.mapIndexedNotNull { index, line -> declaration.matchEntire(line)?.let { index to it } }
        val unique = matches.groupBy { it.second.groupValues[3] }.filterValues { it.size == 1 }
        val paths = mutableListOf<List<Int>>()
        val stack = mutableListOf<Int>()
        for ((index, line) in lines.withIndex()) {
            paths.add(stack.toList())
            for (ch in JavaQuotedText.mask(line).text.substringBefore("//")) {
                if (ch == '{') stack.add(index)
                else if (ch == '}' && stack.isNotEmpty()) stack.removeAt(stack.lastIndex)
            }
        }
        val inserts = linkedMapOf<Int, MutableList<String>>()
        for ((name, definitions) in unique) {
            val (at, match) = definitions.single()
            val word = Regex("\\b${Regex.escape(name)}\\b")
            val uses = lines.indices.filter { word.containsMatchIn(JavaQuotedText.mask(lines[it]).text.substringBefore("//")) }
            if (uses.none { it < at }) continue
            var common = paths[at]
            for (use in uses) common = common.zip(paths[use]).takeWhile { it.first == it.second }.map { it.first }
            val opening = common.lastOrNull() ?: continue
            val type = match.groupValues[2]
            val default = when(type) {
                "boolean" -> "false"
                "byte", "short", "char", "int", "long", "float", "double" -> "0"
                else -> "null"
            }
            val indent = lines[opening].takeWhile { it == ' ' } + "    "
            inserts.getOrPut(opening + 1) { mutableListOf() }.add("$indent$type $name = $default;")
            lines[at] = match.groupValues[1] + name + " = " + match.groupValues[4] + ";"
        }
        for ((at, added) in inserts.entries.sortedByDescending { it.key }) lines.addAll(at, added)
        return lines.joinToString("\n")
    }

}
