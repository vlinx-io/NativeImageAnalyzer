package io.vlinx.image.analyzer.core

/** Value dependence on the heap base, rather than an address used to read a value. */
internal object HeapDerivedValues {
    fun contains(expression: Expr): Boolean {
        val pending = ArrayDeque<Expr>()
        val seen = HashSet<SsaValue>()
        pending.add(expression)
        var found = false
        while (pending.isNotEmpty() && !found) {
            SsaBuilder.rewrite(pending.removeLast()) { e ->
                when (e) {
                    is Expr.Load -> e // A read's address does not become part of its contents.
                    is Expr.Use -> {
                        if (seen.add(e.value)) {
                            e.value.def?.let(pending::addLast)
                            e.value.phiInputs?.values?.forEach(pending::addLast)
                        }
                        e
                    }
                    is Expr.Entry -> {
                        if (TargetAbi.isHeapBase(e.loc)) found = true
                        e
                    }
                    else -> null
                }
            }
        }
        return found
    }
}
