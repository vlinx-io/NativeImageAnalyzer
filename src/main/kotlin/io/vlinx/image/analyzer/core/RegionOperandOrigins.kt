package io.vlinx.image.analyzer.core

/** Move operand references through copies, spills and unanimous phis only.
 * Computations, reads and nontrivial phis stay anchored to their SSA definition,
 * so a surrounding API region cannot absorb the code that produces its input. */
internal object RegionOperandOrigins {
    fun resolve(expression: Expr): Expr {
        val active = HashSet<SsaValue>()
        val memo = HashMap<SsaValue, Expr?>()
        var budget = 4096
        fun visit(e: Expr, depth: Int): Expr? {
            if (depth > 128 || --budget < 0) return null
            return when (e) {
                is Expr.Use -> {
                    val v = e.value
                    if (memo.containsKey(v)) return memo[v]
                    if (!active.add(v)) return null
                    val result = try {
                        when (val d = v.def) {
                            is Expr.Use, is Expr.Ext, is Expr.Trunc, is Expr.Const, is Expr.Entry -> visit(d, depth + 1)
                            null -> {
                                val inputs = v.phiInputs?.values.orEmpty()
                                val origins = inputs.map { visit(it, depth + 1) }
                                if (origins.any { it == null }) null
                                else origins.distinct().singleOrNull() ?: e
                            }
                            else -> e
                        }
                    } finally { active.remove(v) }
                    memo[v] = result
                    result
                }
                is Expr.Ext -> visit(e.a, depth + 1)?.let { e.copy(a = it) }
                is Expr.Trunc -> visit(e.a, depth + 1)?.let { e.copy(a = it) }
                else -> e
            }
        }
        return visit(expression, 0) ?: expression
    }
}
