package io.vlinx.image.analyzer.core

/** Exact allocation classes, independent of inferred signatures and path guards. */
internal object ReferenceOrigins {
    /** Copy identity preserves the defining SSA value: two reads of a mutable field are not one value. */
    fun sameCopiedValue(a: Expr, b: Expr): Boolean {
        fun origin(e: Expr): Expr? {
            var x = e
            val seen = HashSet<SsaValue>()
            while (x is Expr.Use) {
                if (!seen.add(x.value) || seen.size > 64) return null
                val copy = x.value.def as? Expr.Use ?: return x
                x = copy
            }
            return x.takeIf { it is Expr.Entry || it is Expr.CallResult }
        }
        val first = origin(a) ?: return false
        return first == origin(b)
    }

    /** Constructors allocate exactly their owner; an ordinary call's declared
     * return type (and an ordinary caught exception) is only an upper bound. */
    fun allocationType(e: Expr, resolved: (CallSite) -> CorePipeline.ResolvedCall?): String? = when (e) {
        is Expr.Caught -> resolved(e.call)?.takeIf { it.delegation == "throw" }?.sig?.returnType
        is Expr.CallResult -> if (!TargetAbi.isIntReturn(e.loc)) null else resolved(e.call)?.takeIf {
            it.sig.name == "<init>" && it.sig.returnType == it.sig.owner &&
                (it.delegation in setOf("alloc", "alloc-merged", "alloc-reflected", "new") || it.delegation == null && it.sig.isStatic)
        }?.sig?.owner
        else -> null
    }

    fun exactTypes(expression: Expr, leaf: (Expr) -> String?): Set<String>? {
        val todo = ArrayDeque(listOf(expression))
        val seen = HashSet<SsaValue>()
        val types = linkedSetOf<String>()
        while (todo.isNotEmpty()) {
            val e = todo.removeFirst()
            val exact = leaf(e)
            if (exact != null) { types.add(exact); continue }
            when (e) {
                is Expr.Use -> if (seen.add(e.value)) {
                    val v = e.value
                    when {
                        v.isPhi -> {
                            val inputs = v.phiInputs!!.values
                            if (inputs.isEmpty()) return null
                            todo.addAll(inputs)
                        }
                        v.def != null -> todo.add(v.def!!)
                        else -> return null
                    }
                }
                is Expr.Select -> { todo.add(e.yes); todo.add(e.no) }
                else -> return null
            }
        }
        return types.takeIf { it.isNotEmpty() }
    }
}
