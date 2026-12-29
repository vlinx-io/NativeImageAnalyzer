package io.vlinx.image.analyzer.core

/** Evidence for scalar floating returns, independent of any guessed method signature. */
internal object FloatingReturns {
    /** Close tail-call cycles using actual scalar parameter/producer widths. */
    fun forwardedWidth(target: Long, returns: (Long) -> List<Expr>?, entryWidth: (Long, Loc) -> Int?): Int? {
        val methods = HashSet<Long>()
        val values = HashSet<SsaValue>()
        val widths = HashSet<Int>()
        val pending = ArrayDeque<Pair<Long, Expr>>()
        fun method(address: Long): Boolean {
            if (!methods.add(address)) return true
            if (methods.size > 64) return false
            val results = returns(address)?.takeIf { it.isNotEmpty() } ?: return false
            results.forEach { pending.add(address to it) }
            return true
        }
        if (!method(target)) return null
        while (pending.isNotEmpty()) {
            val (owner, e) = pending.removeFirst()
            when (e) {
                is Expr.Use -> if (values.add(e.value)) {
                    val v = e.value
                    if (v.def != null) pending.add(owner to v.def!!)
                    else for (input in v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return null)
                        pending.add(owner to input)
                }
                is Expr.Entry -> widths.add(entryWidth(owner, e.loc)?.takeIf { it == 4 || it == 8 } ?: return null)
                is Expr.CallResult -> if (!TargetAbi.isFpReturn(e.loc) || !method(e.call.target ?: return null)) return null
                else -> {
                    val w = width(e)
                    if (w != null) widths.add(w)
                    else if (e !is Expr.Const || e.value != 0L) return null
                }
            }
        }
        return widths.singleOrNull()
    }

    fun width(value: Expr): Int? {
        val todo = ArrayDeque(listOf(value)); val seen = HashSet<SsaValue>(); val widths = HashSet<Int>()
        while (todo.isNotEmpty()) when (val e = todo.removeLast()) {
            is Expr.Use -> if (seen.add(e.value)) {
                val v = e.value
                if (v.def != null) todo.add(v.def!!)
                else todo.addAll(v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return null)
            }
            is Expr.Insert -> if (e.width == 16 && e.b.width in setOf(4, 8)) widths.add(e.b.width) else return null
            is Expr.Float -> if (e.width in setOf(4, 8) && e.kind != "f2i") widths.add(e.width) else return null
            is Expr.Load -> if (e.width in setOf(4, 8)) widths.add(e.width) else return null
            // Vector zeroing is width-independent; another incoming edge must anchor the scalar width.
            is Expr.Const -> if (e.value != 0L) return null
            else -> return null
        }
        return widths.singleOrNull()
    }

    /** Only copies of xmm0 results, with no conversion or loss of the requested scalar bits. */
    fun sources(value: Expr, width: Int): Set<CallSite>? {
        require(width in setOf(4, 8))
        val todo = ArrayDeque(listOf(value)); val seen = HashSet<SsaValue>(); val calls = HashSet<CallSite>()
        while (todo.isNotEmpty()) when (val e = todo.removeLast()) {
            is Expr.Use -> if (seen.add(e.value)) {
                val v = e.value
                if (v.def != null) todo.add(v.def!!)
                else todo.addAll(v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return null)
            }
            is Expr.CallResult -> if (TargetAbi.isFpReturn(e.loc) && e.width >= width) calls.add(e.call) else return null
            is Expr.Trunc -> if (e.width >= width) todo.add(e.a) else return null
            is Expr.Ext -> if (!e.signed && e.a.width >= width) todo.add(e.a) else return null
            is Expr.Insert -> if (e.width == 16 && e.b.width >= width) todo.add(e.b) else return null
            else -> return null
        }
        return calls.takeIf { it.isNotEmpty() }
    }
}
