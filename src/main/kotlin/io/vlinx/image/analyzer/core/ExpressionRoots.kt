package io.vlinx.image.analyzer.core

/** Follow copies, lossless dword spills and unanimous phi inputs without unfolding cyclic SSA graphs. */
internal class ExpressionRoots(private val select: (Expr.Select) -> Expr? = { null }) {
    private var query: Query? = null

    fun resolve(e: Expr): Expr {
        // Selection callbacks can re-enter this resolver. They must share both
        // the cycle guard and the cache until the outermost query completes.
        query?.let { return it.visit(e) }
        val current = Query()
        query = current
        try { return current.visit(e) } finally { query = null }
    }

    private inner class Query {
        // SSA definitions can change between queries. Reuse roots only within
        // this query, and only when their resolution did not depend on a cycle
        // or the traversal limit.
        val active = HashSet<SsaValue>()
        val resolved = HashMap<SsaValue, Expr>()
        var incomplete = 0
        fun visit(e: Expr): Expr {
            var x = e
            val entered = ArrayList<SsaValue>()
            val generation = incomplete
            fun done(result: Expr): Expr {
                if (generation == incomplete) entered.forEach { resolved[it] = result }
                return result
            }
            try {
                repeat(64) {
                    x = when (val current = x) {
                        is Expr.Use -> {
                            val v = current.value
                            resolved[v]?.let { return done(it) }
                            if (!active.add(v)) { incomplete++; return current }
                            entered.add(v)
                            v.def ?: run {
                                var root: Expr? = null
                                for (input in v.phiInputs?.values.orEmpty()) {
                                    if (input is Expr.Use && input.value === v) continue
                                    val before = incomplete
                                    val candidate = visit(input)
                                    // A cyclic subquery has no independent root proof.
                                    // Stop here instead of expanding every other path
                                    // through the same cyclic diamond graph.
                                    if (before != incomplete) return current
                                    if (root != null && root != candidate) return done(current)
                                    root = candidate
                                }
                                root ?: return done(current)
                            }
                        }
                        is Expr.Select -> select(current) ?: return done(current)
                        is Expr.Ext -> {
                            // A zero-extended dword survives a four-byte spill.
                            // Cancel the round trip before comparing phi inputs,
                            // sharing this query's cycle guard through the casts.
                            if (current.signed || current.width != 8 || current.a.width != 4)
                                return done(current)
                            val low = visit(current.a)
                            if (low !is Expr.Trunc || low.width != 4) return done(current)
                            val wide = visit(low.a)
                            if (wide !is Expr.Ext || wide.signed || wide.width != 8 || wide.a.width != 4)
                                return done(current)
                            return done(wide)
                        }
                        else -> return done(current)
                    }
                }
                incomplete++
                return x
            } finally {
                entered.forEach(active::remove)
            }
        }
    }
}
