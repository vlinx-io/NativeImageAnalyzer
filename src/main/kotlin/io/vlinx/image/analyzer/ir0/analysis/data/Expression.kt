package io.vlinx.image.analyzer.ir0.analysis.data


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/25
 */

class Expression(val items: List<Any?>) {

    private fun rootOperator(): String? {
        if (items.size == 1) return (items[0] as? Expression)?.rootOperator()
        var depth = 0
        var root: String? = null
        for (item in items) {
            if (item !is String) continue
            if (item == "(") depth++
            else if (item == ")") depth--
            else if (depth == 0 && item in precedence &&
                (root == null || precedence.getValue(item) <= precedence.getValue(root))) root = item
        }
        return root
    }

    fun isArithmetic(): Boolean = rootOperator() in setOf("+", "-", "*", "/", "%")

    companion object {
        private val precedence = mapOf("|" to 1, "^" to 2, "&" to 3,
            "<<" to 4, ">>" to 4, ">>>" to 4, "+" to 5, "-" to 5,
            "*" to 6, "/" to 6, "%" to 6)
    }

    override fun toString(): String {
        val builder = StringBuilder()
        for ((index, item) in items.withIndex()) {
            val child = item as? Expression
            val parentOp = if (items.size == 3) items[1]?.toString() else null
            val childOp = child?.rootOperator()
            val parentRank = precedence[parentOp]
            val childRank = precedence[childOp]
            // Keep the native expression tree across its textual IR boundary.
            // Equal-precedence right children also need grouping: a/(b*c),
            // a-(b-c), and floating a+(b+c) must not be reassociated.
            val group = parentRank != null && childRank != null &&
                (childRank < parentRank || (index == 2 && childRank == parentRank))
            if (group) builder.append('(')
            builder.append(item.toString())
            if (group) builder.append(')')
        }
        return builder.toString()
    }

}