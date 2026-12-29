package io.vlinx.image.analyzer.core

/** Preserve a hub guard across lossless copies of a zero-extended compressed reference. */
internal object ReferenceGuards {
    /** Representation conversion only. Callers must already know this word is
     * a reference; a lossless dword alone proves no object or class identity. */
    fun decodedWord(expression: Expr, abi: TargetAbi = TargetAbi.current()): Expr? {
        if (expression.width !in setOf(4, 8) || !DwordValues.lossless(expression)) return null
        val word = if (expression.width == 4) Expr.Ext(expression, false, 8) else expression
        return Expr.Binary(BinOp.ADD, Expr.Entry(abi.heapBaseLoc, 8),
            Expr.Binary(BinOp.MUL, word, Expr.Const(8, 8), 8), 8)
    }

    /** Expr.Load is structurally equal for two reads of the same address.
     * A later read need not retain the tested object (writes, calls, volatile
     * reads). Until guards carry memory SSA, only propagate a loaded argument
     * when its normalized load has one producer in the method. */
    fun loadCounts(definitions: Iterable<Expr>): Map<Expr.Load, Int> {
        val counts = HashMap<Expr.Load, Int>()
        for (definition in definitions) SsaBuilder.rewrite(definition) { e ->
            if (e is Expr.Load) counts[e] = (counts[e] ?: 0) + 1
            null
        }
        return counts
    }

    fun uniqueLoads(expression: Expr, counts: Map<Expr.Load, Int>): Boolean {
        var unique = true
        SsaBuilder.rewrite(key(expression)) { e ->
            if (e is Expr.Load && counts[e] != 1) unique = false
            null
        }
        return unique
    }

    /** Edge guards obey the same memory-identity requirement as argument
     * guards: equal addresses alone do not identify separate loaded values. */
    fun inputType(expression: Expr, predecessor: Long, successor: Long,
                  edges: Map<Pair<Long, Long>, GuardJoins.Fact>,
                  counts: Map<Expr.Load, Int>): String? =
        if (uniqueLoads(expression, counts))
            GuardJoins.inputBound(expression, predecessor, successor, edges, ::key)
        else null

    /** A positive native hub check can type a call argument before its loaded
     * field has a nominal type. Negative checks or a small closed-world class
     * set alone cannot turn an otherwise unknown value into a reference. */
    fun positiveType(expression: Expr, block: Long?,
                     guards: Map<Pair<Long, Expr>, Pair<Set<String>, Boolean>>,
                     dominator: (Long) -> Long?, common: (Set<String>) -> String?): String? {
        val value = key(expression)
        var at = block ?: return null
        val seen = HashSet<Long>()
        val excluded = HashSet<String>()
        var possible: Set<String>? = null
        while (seen.add(at) && seen.size <= 10000) {
            guards[at to value]?.let { (types, positive) ->
                // The closest exact positive edge remains a local proof even
                // when an earlier exclusion makes the whole path unreachable.
                if (positive && types.size == 1) return types.single()
                if (positive) possible = possible?.intersect(types) ?: types else excluded.addAll(types)
            }
            at = dominator(at) ?: break
        }
        return possible?.minus(excluded)?.takeIf { it.isNotEmpty() }?.let(common)
    }

    fun key(expression: Expr): Expr {
        val roots = ExpressionRoots()
        fun strip(e: Expr): Expr = roots.resolve(e)
        fun unsignedWord(e: Expr): Expr {
            val x = strip(e)
            if (x !is Expr.Ext || x.signed || x.width != 8 || x.a.width != 4) return x
            var low = strip(x.a)
            while (low is Expr.Trunc && low.width == 4) {
                val wide = strip(low.a)
                if (wide !is Expr.Ext || wide.signed || wide.a.width != 4) break
                low = strip(wide.a)
            }
            return Expr.Ext(low, false, 8)
        }
        val x = strip(expression)
        if (x !is Expr.Binary || x.op != BinOp.ADD || x.width != 8) return x
        val base = strip(x.a)
        val scaled = strip(x.b) as? Expr.Binary ?: return x
        if (!TargetAbi.isHeapBaseEntry(base) || scaled.op != BinOp.MUL || scaled.width != 8 ||
            strip(scaled.b) != Expr.Const(8, 8)) return x
        return Expr.Binary(BinOp.ADD, base, Expr.Binary(BinOp.MUL, unsignedWord(scaled.a), Expr.Const(8, 8), 8), 8)
    }
}
