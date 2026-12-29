package io.vlinx.image.analyzer.codegen

/** Fold explicit native exception markers without confusing an earlier nested
 * callable's catch with the currently protected operation. */
internal object JavaExceptionMarkers {
    fun fold(code: String, catchBodyMarkerPrefix: String, catchBodyEndMarker: String, protectedStmtMarker: String): String {
        fun stripCatchBodyMarkers(text: String): String = text.lines().filterNot {
            val line = it.trim()
            line.startsWith(catchBodyMarkerPrefix) || line == catchBodyEndMarker || line == protectedStmtMarker
        }.joinToString("\n")
        if (!code.contains(catchBodyMarkerPrefix)) return stripCatchBodyMarkers(code)

        val lines = code.lines()
        val catchMarkerIndexes = lines.indices.filter { lines[it].trim().startsWith(catchBodyMarkerPrefix) }
        if (catchMarkerIndexes.isEmpty()) return stripCatchBodyMarkers(code)
        val protectedStart = lines.indexOfFirst { it.trim() == protectedStmtMarker }
        // An already generated catch belongs to this protected region only
        // when it follows the protection marker and precedes its handler.
        // A catch inside an earlier lambda is a different lexical scope.
        if (protectedStart >= 0 && (protectedStart until catchMarkerIndexes.first()).any {
                lines[it].trim().startsWith("} catch (") }) return stripCatchBodyMarkers(code)

        // 同一个 catch 在编译后可能有多个入口(landing pad)，标记重复但类型相同，取其一即可；
        // 类型不同则是多个 catch 子句，形状超出这里能处理的范围，不猜。
        val markerTypes = catchMarkerIndexes.map {
            lines[it].trim().removePrefix(catchBodyMarkerPrefix).trim()
        }
        if (markerTypes.distinct().size > 1) return stripCatchBodyMarkers(code)
        val exceptionType = markerTypes.first().substringAfterLast('.')
        if (exceptionType.isBlank()) return stripCatchBodyMarkers(code)

        val signatureIndex = lines.indexOfFirst { it.trimEnd().endsWith("{") }
        val closingIndex = lines.indexOfLast { it.trim() == "}" }
        val firstCatchMarker = catchMarkerIndexes.first()
        if (signatureIndex < 0 || firstCatchMarker <= signatureIndex) return stripCatchBodyMarkers(code)
        if (closingIndex <= firstCatchMarker) return stripCatchBodyMarkers(code)

        // try 体 = 被标记为受保护的那些语句(标记打在语句前一行)。
        // 用异常表的地址划界，而不是"catch 标记之前的所有代码" ——
        // 后者会把 try/catch 之后的公共代码也收进 try，读的人会以为它们受保护。
        fun isMarkerLine(line: String): Boolean {
            val t = line.trim()
            return t == protectedStmtMarker || t == catchBodyEndMarker || t.startsWith(catchBodyMarkerPrefix)
        }

        val protectedMarkerIndexes = lines.indices.filter { lines[it].trim() == protectedStmtMarker }
        val markedStmtIndexes = protectedMarkerIndexes
            .map { it + 1 }
            .filter { it < firstCatchMarker && lines[it].isNotBlank() && !isMarkerLine(lines[it]) }

        // 没有受保护标记时(合成语句走的输出路径拿不到原始地址)，退回到
        // "catch 标记之前的方法体都算 try 体"。这对 try/catch 之后没有公共代码的
        // 形状是准确的，也正是此前唯一能处理的形状。
        val protectedStmtIndexes = if (markedStmtIndexes.isNotEmpty()) {
            markedStmtIndexes
        } else {
            (signatureIndex + 1 until firstCatchMarker).filter {
                lines[it].isNotBlank() && !isMarkerLine(lines[it])
            }
        }
        if (protectedStmtIndexes.isEmpty()) return stripCatchBodyMarkers(code)

        val firstProtectedMarker = if (protectedMarkerIndexes.isNotEmpty()) {
            protectedMarkerIndexes.first()
        } else {
            protectedStmtIndexes.first()
        }
        val protectedSet = protectedStmtIndexes.toSet()

        val beforeTry = (signatureIndex + 1 until firstProtectedMarker)
            .map { lines[it] }.filterNot { isMarkerLine(it) }.filter { it.isNotBlank() }
        val tryBody = protectedStmtIndexes.map { lines[it] }.filterNot { isMarkerLine(it) }
        val afterTry = (firstProtectedMarker until firstCatchMarker)
            .filterNot { protectedSet.contains(it) }
            .map { lines[it] }.filterNot { isMarkerLine(it) }.filter { it.isNotBlank() }

        // catch 体到汇合点为止；没有汇合点标记时算到方法结尾
        val endMarkerIndex = lines.indexOfFirst { it.trim() == catchBodyEndMarker }
        val catchEnd = if (endMarkerIndex > firstCatchMarker) endMarkerIndex else closingIndex
        val catchBody = (firstCatchMarker + 1 until catchEnd)
            .map { lines[it] }.filterNot { isMarkerLine(it) }.filter { it.isNotBlank() }
        val tail = (catchEnd until closingIndex)
            .map { lines[it] }.filterNot { isMarkerLine(it) }.filter { it.isNotBlank() }

        val indent = lines[protectedStmtIndexes.first()].takeWhile { it == ' ' }
        val unit = "    "
        val rebuilt = mutableListOf<String>()
        rebuilt += lines.subList(0, signatureIndex + 1)
        rebuilt += beforeTry
        rebuilt += "$indent" + "try {"
        tryBody.forEach { rebuilt += indent + unit + it.trimStart() }
        rebuilt += "$indent} catch ($exceptionType e) {"
        catchBody.forEach { rebuilt += indent + unit + it.trimStart() }
        rebuilt += "$indent}"
        rebuilt += afterTry
        rebuilt += tail
        rebuilt += lines.subList(closingIndex, lines.size).filterNot { isMarkerLine(it) }
        return rebuilt.joinToString("\n")
    }

}
