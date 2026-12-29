package io.vlinx.image.analyzer.core

/** Lock pairing needs a saved value, not equality of two memory expressions.
 * Full-width copies and unanimous phi inputs preserve that value. A computed
 * SSA definition is an opaque snapshot; separately loaded fields stay distinct. */
internal object MonitorIdentity {
    fun same(a: Expr, b: Expr): Boolean {
        fun origin(expression: Expr, active: MutableSet<SsaValue>): Expr? {
            if (expression.width != 8) return null
            return when (expression) {
                is Expr.Entry, is Expr.CallResult, is Expr.Const -> expression
                is Expr.Use -> {
                    val value = expression.value
                    if (!active.add(value)) return null
                    try {
                        val definition = value.def
                        when (definition) {
                            is Expr.Use, is Expr.Entry, is Expr.CallResult, is Expr.Const -> origin(definition, active)
                            null -> {
                                val inputs = value.phiInputs?.values?.filterNot { it is Expr.Use && it.value === value }
                                    ?.takeIf { it.isNotEmpty() } ?: return null
                                var common: Expr? = null
                                for (input in inputs) {
                                    val root = origin(input, active) ?: return null
                                    if (common != null && common != root) return null
                                    common = root
                                }
                                common
                            }
                            else -> expression
                        }
                    } finally { active.remove(value) }
                }
                else -> null
            }
        }
        val x = origin(a, hashSetOf()) ?: return false
        val y = origin(b, hashSetOf()) ?: return false
        return x == y
    }
}
