package io.vlinx.image.analyzer.core

/** Prove equality of native receiver addresses through copies and lossless spill conversions. */
internal object ObjectIdentity {
    fun same(a: Expr, b: Expr): Boolean {
        val roots = ExpressionRoots()
        fun root(e: Expr, depth: Int = 0): Expr {
            val x = roots.resolve(e)
            if (depth >= 64) return x
            // Resolve SSA copies between casts before cancelling a matching
            // extension/truncation. A truncation of an arbitrary long stays.
            return when (x) {
                is Expr.Ext -> SsaBuilder.simplify(x.copy(a = root(x.a, depth + 1)))
                is Expr.Trunc -> SsaBuilder.simplify(x.copy(a = root(x.a, depth + 1)))
                else -> x
            }
        }
        fun decoded(e: Expr): Expr? {
            if (e !is Expr.Binary || e.op != BinOp.ADD || e.width != 8) return null
            val p = root(e.a); val q = root(e.b)
            val scale = (if (TargetAbi.isHeapBaseEntry(p)) q else if (TargetAbi.isHeapBaseEntry(q)) p else null) as? Expr.Binary ?: return null
            if (scale.op != BinOp.MUL || scale.width != 8 || root(scale.b) != Expr.Const(8, 8)) return null
            val value = root(scale.a)
            return if (value is Expr.Ext && !value.signed && value.width == 8 && value.a.width == 4)
                root(value.a) else value
        }
        val x = root(a); val y = root(b)
        if (x == y) return true
        val dx = decoded(x); val dy = decoded(y)
        return dx != null && dy != null && dx == dy
    }
}
