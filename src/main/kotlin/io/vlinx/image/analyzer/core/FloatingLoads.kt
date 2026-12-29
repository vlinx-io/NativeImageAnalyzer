package io.vlinx.image.analyzer.core

/** Loads consumed as scalar floating bits, without an intervening conversion. */
internal object FloatingLoads {
    fun collect(expressions: Sequence<Expr>): Set<Expr.Load> {
        val loads = HashSet<Expr.Load>()
        fun operand(root: Expr, width: Int) {
            if (width !in setOf(4, 8)) return
            val todo = ArrayDeque(listOf(root))
            val seen = HashSet<SsaValue>()
            while (todo.isNotEmpty()) when (val e = todo.removeLast()) {
                is Expr.Use -> if (seen.add(e.value)) {
                    e.value.def?.let(todo::add) ?: e.value.phiInputs?.values?.let(todo::addAll)
                }
                is Expr.Trunc -> if (e.width >= width) todo.add(e.a)
                is Expr.Ext -> if (e.a.width >= width) todo.add(e.a)
                is Expr.Insert -> if (e.b.width >= width) todo.add(e.b)
                is Expr.Select -> { todo.add(e.yes); todo.add(e.no) }
                is Expr.Load -> if (e.width == width) loads.add(e)
                else -> {} // Arithmetic/conversions do not preserve the original bits.
            }
        }
        for (e in expressions) SsaBuilder.rewrite(e) { n ->
            when {
                n is Expr.Float && (n.kind in setOf("add", "sub", "mul", "div", "sqrt", "min", "max", "f2i", "f2f") ||
                    n.kind.startsWith("cmp") || n.kind.startsWith("round")) -> n.args.forEach { operand(it, it.width) }
                n is Expr.Flags && n.kind == FlagKind.FCMP -> {
                    operand(n.a, n.operandWidth); operand(n.b, n.operandWidth)
                }
            }
            null
        }
        return loads
    }
}
