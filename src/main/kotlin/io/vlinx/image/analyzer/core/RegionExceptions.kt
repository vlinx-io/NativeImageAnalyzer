package io.vlinx.image.analyzer.core

/** Exception values produced within a region, rather than ordinary values reaching a shared block. */
internal object RegionExceptions {
    fun caught(expression: Expr, inside: Set<SsaValue>, calls: Set<CallSite>,
               implicitFactory: (CallSite) -> Boolean): Boolean {
        val active = HashSet<SsaValue>()
        fun visit(e: Expr): Boolean = when (e) {
            is Expr.Caught -> e.call in calls
            is Expr.CallResult -> e.call in calls && TargetAbi.isIntReturn(e.loc) && implicitFactory(e.call)
            is Expr.Use -> {
                val v = e.value
                if (v !in inside || active.size >= 64 || !active.add(v)) false else try {
                    v.def?.let(::visit) ?: v.phiInputs?.values?.let { it.isNotEmpty() && it.all(::visit) } ?: false
                } finally { active.remove(v) }
            }
            else -> false
        }
        return visit(expression)
    }
}
