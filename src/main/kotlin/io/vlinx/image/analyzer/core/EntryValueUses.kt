package io.vlinx.image.analyzer.core

/** Entry values demanded by effects, observations, calls and actual returns.
 * SSA spills and reloads are copies; their existence alone is not a use. */
internal object EntryValueUses {
    fun live(ssa: SsaFunction, callInputs: (CallSite) -> List<Loc>?, returns: Set<Loc>): Set<Loc>? {
        if (ssa.unsupported.isNotEmpty()) return null
        val entries = hashSetOf<Loc>()
        val seen = hashSetOf<SsaValue>()
        val pending = ArrayDeque<Expr>()
        fun demand(e: Expr) { pending.add(e) }
        for (block in ssa.blocks.values) for (st in block.stmts) when (st) {
            is Stmt.Store -> { demand(st.target); demand(st.value) }
            is Stmt.Branch -> demand(st.cond)
            is Stmt.Call -> {
                val locations = callInputs(st.site)
                if (locations == null) st.site.env.values.forEach(::demand)
                else for (loc in locations) demand(st.site.env[loc] ?: return null)
                st.site.indirect?.let(::demand)
            }
            is Stmt.Return -> for (loc in returns) demand(st.env[loc] ?: return null)
            is Stmt.Intrinsic -> st.args.forEach(::demand)
            is Stmt.Assign -> st.value.def?.let { e ->
                // Even an unused memory read or division can throw. Do not
                // confuse a dead result with an unobserved input.
                if (ConstructorDelegation.observable(e)) demand(e)
            }
            is Stmt.Terminate -> Unit
        }
        while (pending.isNotEmpty()) SsaBuilder.rewrite(pending.removeLast()) { e ->
            when (e) {
                is Expr.Entry -> entries.add(e.loc)
                is Expr.Use -> if (seen.add(e.value)) {
                    e.value.def?.let(::demand)
                    e.value.phiInputs?.values?.forEach(::demand)
                }
                else -> Unit
            }
            null
        }
        return entries
    }
}
