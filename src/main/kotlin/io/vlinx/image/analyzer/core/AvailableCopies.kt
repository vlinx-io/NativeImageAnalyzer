package io.vlinx.image.analyzer.core

/** Recover an already available value through later copies, without moving reads or computations. */
internal object AvailableCopies {
    fun before(expression: Expr, available: (SsaValue) -> Boolean): Expr? {
        val active = HashSet<SsaValue>()
        val memo = HashMap<SsaValue, Expr?>()
        fun visit(e: Expr, allowScaled: Boolean = false): Expr? {
            return when (e) {
                is Expr.Const, is Expr.Entry -> e
                is Expr.Ext -> visit(e.a, allowScaled)?.let { e.copy(a = it) }
                is Expr.Trunc -> visit(e.a, allowScaled)?.let { e.copy(a = it) }
                // Allow pure SVM heap-base constant / compressed-reference decompression (`r14 + K` or `r14 + (ref << 3)`),
                // without hoisting arbitrary user arithmetic computations.
                is Expr.Binary -> when {
                    allowScaled && ((e.op == BinOp.MUL && (e.b as? Expr.Const)?.value == 8L) ||
                        (e.op == BinOp.SHL && (e.b as? Expr.Const)?.value == 3L)) ->
                        visit(e.a, false)?.let { e.copy(a = it) }
                    allowScaled && e.op == BinOp.MUL && (e.a as? Expr.Const)?.value == 8L ->
                        visit(e.b, false)?.let { e.copy(b = it) }
                    !allowScaled && e.op == BinOp.ADD -> {
                        val a = visit(e.a, false)
                        val b = visit(e.b, false)
                        when {
                            a != null && TargetAbi.isHeapBaseEntry(a) -> visit(e.b, true)?.let { e.copy(a = a, b = it) }
                            b != null && TargetAbi.isHeapBaseEntry(b) -> visit(e.a, true)?.let { e.copy(a = it, b = b) }
                            else -> null
                        }
                    }
                    else -> null
                }
                is Expr.Use -> {
                    val v = e.value
                    when {
                        available(v) -> e
                        !allowScaled && memo.containsKey(v) -> memo[v]
                        active.size >= 64 -> null
                        !active.add(v) -> null
                        else -> {
                            val result = try {
                                val definition = v.def
                                if (definition != null) visit(definition, allowScaled) else {
                                    val inputs = v.phiInputs?.values.orEmpty()
                                    val values = inputs.map { visit(it, allowScaled) }
                                    values.takeIf { it.isNotEmpty() && it.none { x -> x == null } }
                                        ?.distinct()?.singleOrNull()
                                }
                            } finally { active.remove(v) }
                            if (!allowScaled) memo[v] = result
                            result
                        }
                    }
                }
                else -> null
            }
        }
        return visit(expression)
    }
}
