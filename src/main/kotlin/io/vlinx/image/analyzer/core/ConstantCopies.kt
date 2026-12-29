package io.vlinx.image.analyzer.core

/** Exact constant bits through register/stack copies and explicit width changes. */
internal object ConstantCopies {
    fun resolve(e: Expr, opaque: (SsaValue) -> Boolean = { false }): Expr.Const? {
        val seen = HashSet<SsaValue>()
        fun visit(x: Expr, depth: Int): Expr.Const? {
            if (depth > 64) return null
            return when (x) {
                is Expr.Const -> if (x.width in setOf(1, 2, 4, 8))
                    Expr.Const(SsaBuilder.truncate(x.value, x.width), x.width)
                    else x.takeIf { it.width in setOf(16, 32) && it.value == 0L }
                is Expr.Use -> if (!opaque(x.value) && seen.add(x.value)) x.value.def?.let { visit(it, depth + 1) } else null
                is Expr.Trunc -> if (x.width in setOf(1, 2, 4, 8) && x.width <= x.a.width)
                    visit(x.a, depth + 1)?.let { Expr.Const(SsaBuilder.truncate(it.value, x.width), x.width) } else null
                is Expr.Ext -> if (x.a.width in setOf(1, 2, 4, 8) && x.width in setOf(1, 2, 4, 8) && x.width >= x.a.width)
                    visit(x.a, depth + 1)?.let {
                        val bits = if (x.signed || x.a.width == 8) SsaBuilder.truncate(it.value, x.a.width)
                            else it.value and ((1L shl (x.a.width * 8)) - 1)
                        Expr.Const(SsaBuilder.truncate(bits, x.width), x.width)
                    } else null
                else -> null // Phi, arithmetic, loads and conversions need separate evidence.
            }
        }
        return visit(e, 0)
    }
}
