package io.vlinx.image.analyzer.core

/** Prove that truncating to a dword and zero-extending it preserves the value. */
internal object DwordValues {
    private fun isCompressedPointerExpr(e: Expr): Boolean {
        if (e !is Expr.Binary || (e.op != BinOp.SHR && e.op != BinOp.SAR)) return false
        var shift = e.b
        while (shift is Expr.Use && shift.value.def != null) shift = shift.value.def!!
        if ((shift as? Expr.Const)?.value != 3L) return false
        var sub = e.a
        while (sub is Expr.Use && sub.value.def != null) sub = sub.value.def!!
        if (sub !is Expr.Binary || sub.op != BinOp.SUB) return false
        var base = sub.b
        while (base is Expr.Use && base.value.def != null) base = base.value.def!!
        return TargetAbi.isHeapBaseEntry(base)
    }

    fun lossless(expression: Expr): Boolean {
        val active = HashSet<SsaValue>()
        val known = HashMap<SsaValue, Boolean>()
        fun visit(e: Expr): Boolean {
            if (e.width in 1..4 || isCompressedPointerExpr(e)) return true
            return when (e) {
                is Expr.Const -> e.value in 0L..0xffffffffL
                is Expr.Ext -> !e.signed && e.a.width in 1..4
                is Expr.Select -> visit(e.yes) && visit(e.no)
                is Expr.Use -> {
                    val v = e.value
                    known[v]?.let { return it }
                    if (!active.add(v)) return false
                    val result = try {
                        v.def?.let(::visit) ?: v.phiInputs?.values?.let { it.isNotEmpty() && it.all(::visit) } ?: false
                    } finally { active.remove(v) }
                    known[v] = result
                    result
                }
                else -> false
            }
        }
        return visit(expression)
    }
}
