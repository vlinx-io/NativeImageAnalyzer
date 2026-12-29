package io.vlinx.image.analyzer.core

/** Prove that normal factory exits return the sole owner allocation on their path. */
internal object ConstructorAllocations {
    fun valid(blocks: Map<Long, SsaBlock>, entry: Long, live: Set<Long>, allocations: Set<CallSite>,
              successors: (Long) -> List<Long>): Boolean {
        if (allocations.isEmpty() || entry !in live) return false
        fun origins(expression: Expr): Set<CallSite>? {
            val values = HashSet<SsaValue>()
            val pending = ArrayDeque(listOf(expression))
            val found = HashSet<CallSite>()
            while (pending.isNotEmpty()) when (val e = pending.removeLast()) {
                is Expr.CallResult -> {
                    if (!TargetAbi.isIntReturn(e.loc) || e.call !in allocations) return null
                    found.add(e.call)
                }
                is Expr.Use -> if (values.add(e.value)) {
                    val v = e.value
                    when {
                        v.def != null -> pending.add(v.def!!)
                        !v.phiInputs.isNullOrEmpty() -> pending.addAll(v.phiInputs!!.values)
                        else -> return null
                    }
                }
                else -> return null
            }
            return found.takeIf { it.isNotEmpty() }
        }
        val pending = ArrayDeque<Pair<Long, CallSite?>>()
        pending.add(entry to null)
        val seen = HashSet<Pair<Long, CallSite?>>()
        var hasReturn = false
        while (pending.isNotEmpty()) {
            val state = pending.removeLast()
            if (!seen.add(state)) continue
            val (block, previous) = state
            var allocated = previous
            for (statement in blocks.getValue(block).stmts) when (statement) {
                is Stmt.Call -> if (statement.site in allocations) {
                    // Also rejects repeated execution of one site on a backedge.
                    if (allocated != null) return false
                    allocated = statement.site
                }
                is Stmt.Return -> {
                    hasReturn = true
                    val returned = TargetAbi.intReturn(statement.env) ?: return false
                    val roots = origins(returned) ?: return false
                    if (allocated == null || allocated !in roots) return false
                }
                else -> {}
            }
            for (next in successors(block)) if (next in live) pending.add(next to allocated)
        }
        return hasReturn
    }
}
