package io.vlinx.image.analyzer.core

/** Field displacement from a proven compressed reference, without recursively typing its phi. */
internal object CompressedAddresses {
    fun offset(expression: Expr, reference: (Expr) -> Boolean): Long? {
        val terms = ArrayList<Expr>()
        fun flatten(e: Expr) {
            if (e is Expr.Binary && e.op == BinOp.ADD && e.width == 8) {
                flatten(e.a); flatten(e.b)
            } else terms.add(e)
        }
        flatten(expression)
        var heap = false; var ref = false; var offset = 0L
        for (e in terms) when {
            TargetAbi.isHeapBaseEntry(e) -> { if (heap) return null; heap = true }
            e is Expr.Const && e.width == 8 -> offset += e.value
            e is Expr.Binary && e.op == BinOp.MUL && e.width == 8 -> {
                val value = when {
                    e.b == Expr.Const(8, 8) -> e.a
                    e.a == Expr.Const(8, 8) -> e.b
                    else -> return null
                }
                if (ref || !reference(value)) return null
                ref = true
            }
            else -> return null
        }
        return offset.takeIf { heap && ref }
    }
}
