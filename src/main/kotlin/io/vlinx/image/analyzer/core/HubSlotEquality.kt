package io.vlinx.image.analyzer.core

/** A u16 equality candidate, not yet a type proof. The caller must prove that
 * the load is from the object's hub and that its passing set is one type. */
internal object HubSlotEquality {
    data class Match(val load: Expr.Load, val value: Int)

    fun match(flags: Expr.Flags, cc: Cc, resolve: (Expr) -> Expr): Match? {
        if (flags.kind != FlagKind.CMP || cc !in setOf(Cc.E, Cc.NE) ||
            flags.operandWidth !in setOf(2, 4, 8)) return null
        val a = resolve(flags.a); val b = resolve(flags.b)
        val constant = (b as? Expr.Const) ?: (a as? Expr.Const) ?: return null
        var value = if (b is Expr.Const) a else b
        var narrowedTo2 = flags.operandWidth == 2
        while (true) {
            value = resolve(value)
            value = when (val x = value) {
                is Expr.Ext -> if ((!x.signed || (narrowedTo2 && x.a.width == 2)) && x.a.width >= 2 && x.width >= x.a.width) x.a else return null
                is Expr.Trunc -> if (x.width >= 2) { if (x.width == 2) narrowedTo2 = true; x.a } else return null
                is Expr.Binary -> if (x.op == BinOp.AND) {
                    val ca = (resolve(x.a) as? Expr.Const)?.value
                    val cb = (resolve(x.b) as? Expr.Const)?.value
                    when {
                        cb == 0xffffL -> { narrowedTo2 = true; x.a }
                        ca == 0xffffL -> { narrowedTo2 = true; x.b }
                        else -> break
                    }
                } else break
                else -> break
            }
        }
        val load = (value as? Expr.Load)?.takeIf { it.width == 2 || (it.width == 4 && narrowedTo2) } ?: return null
        val k = when (flags.operandWidth) {
            2 -> constant.value and 0xffffL
            4 -> constant.value and 0xffffffffL
            else -> constant.value
        }
        if (k !in 0..65535L) return null
        return Match(load, k.toInt())
    }
}
