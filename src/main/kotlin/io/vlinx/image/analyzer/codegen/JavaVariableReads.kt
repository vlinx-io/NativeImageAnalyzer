package io.vlinx.image.analyzer.codegen

/** Read names used by late dead-assignment cleanup. */
internal object JavaVariableReads {
    fun inLine(line: String): Set<String> {
        val t = line.trim()
        val ident = Regex("""[A-Za-z_$][\w$]*""")
        val eq = t.indexOf('=')
        val isAssign = eq > 0 && t.getOrNull(eq + 1) != '=' && t[eq - 1] !in "=!<>+-*/&|^"
        if (!isAssign) return ident.findAll(t).map { it.value }.toSet()
        val lhs = t.substring(0, eq).trim()
        val rhs = t.substring(eq + 1)
        val rhsReads = ident.findAll(rhs).map { it.value }.toSet()
        // 写数组元素要先读到数组本身，`arr[i] = x` 里的 arr 是读，不是写入目标。
        // 当成写入目标的话，一个只往里存、不往外取的数组会被判成"从没读过"，
        // 连 new 出来那行一起删掉(arraytest 实测)。
        // Brackets in a declaration type (Object[] copy = source) do not read copy.
        if (lhs.endsWith(']')) return ident.findAll(lhs).map { it.value }.toSet() + rhsReads
        val target = lhs.substringAfterLast(' ')
        val lhsReads = ident.findAll(lhs).map { it.value }.filter { it != target }.toSet()
        return lhsReads + rhsReads
    }

}
