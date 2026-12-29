package io.vlinx.image.analyzer.core

/** Bit-preserving alternatives for a compressed reference; conditions are separate uses. */
internal object ReferenceChoices {
    fun peel(e: Expr): Expr = when {
        e is Expr.Ext && !e.signed -> peel(e.a)
        e is Expr.Trunc && e.width >= 4 -> peel(e.a)
        else -> e
    }

    fun sources(e: Expr): List<SsaValue> = when (val x = peel(e)) {
        is Expr.Use -> listOf(x.value)
        is Expr.Select -> sources(x.yes) + sources(x.no)
        else -> emptyList()
    }

    fun conditions(e: Expr): List<Expr> = when (val x = peel(e)) {
        is Expr.Select -> listOf(x.cond) + conditions(x.yes) + conditions(x.no)
        else -> emptyList()
    }
}
