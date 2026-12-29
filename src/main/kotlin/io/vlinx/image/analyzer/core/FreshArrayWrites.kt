package io.vlinx.image.analyzer.core

/** Only direct, constant-offset writes into arrays allocated on the current path. */
internal object FreshArrayWrites {
    fun contains(address: Expr, width: Int, allocations: Map<CallSite, Long>, value: (Expr) -> Expr): Boolean {
        val base = value(address)
        if (base !is Expr.Binary || base.op != BinOp.ADD || base.width != 8) return false
        val offset = value(base.b) as? Expr.Const ?: return false
        if (offset.value < 0) return false
        val result = value(base.a) as? Expr.CallResult ?: return false
        val size = allocations[result.call] ?: return false
        return TargetAbi.isIntReturn(result.loc) && width > 0 && offset.value <= size - width
    }
}
