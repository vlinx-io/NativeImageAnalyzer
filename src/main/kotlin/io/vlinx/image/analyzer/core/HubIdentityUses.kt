package io.vlinx.image.analyzer.core

/** Materialize decoded hubs for proved native type-test comparisons and
 * explicitly `java.lang.Class`-typed call receivers/arguments. Returning,
 * storing, or passing a hub into any other escape stays rejected. */
internal object HubIdentityUses {
    fun prove(values: Collection<SsaValue>, observations: Collection<Expr>, escapes: Collection<Expr>,
              classTypedCalls: Collection<Expr> = emptyList(),
              isClassConstant: (Expr) -> Boolean): Set<Expr> {
        val carriers = hashSetOf<SsaValue>()
        val pointers = hashSetOf<Expr>()
        val comparisons = hashSetOf<Expr.Flags>()

        fun collect(expression: Expr): Pair<Set<SsaValue>, Set<Expr>>? {
            val nodes = hashSetOf<SsaValue>()
            val roots = hashSetOf<Expr>()
            val active = hashSetOf<SsaValue>()
            fun visit(e: Expr, depth: Int): Boolean {
                if (depth > 64 || e.width != 8) return false
                if (e is Expr.Use) {
                    val v = e.value
                    if (v in active) return false
                    if (v in nodes) return true
                    active.add(v)
                    val valid = if (v.isPhi) v.phiInputs!!.values.let { inputs ->
                        inputs.isNotEmpty() && inputs.all { visit(it, depth + 1) }
                    } else v.def?.let { visit(it, depth + 1) } == true
                    active.remove(v)
                    if (valid) nodes.add(v)
                    return valid
                }
                if (TargetAbi.isHeapBaseEntry(e) || isClassConstant(e)) return true
                if (HubPointers.objectOf(e) == null) return false
                roots.add(e)
                return true
            }
            return if (visit(expression, 0) && roots.isNotEmpty()) nodes to roots else null
        }

        val expressions = values.flatMap { listOfNotNull(it.def) + it.phiInputs?.values.orEmpty() } + observations + escapes + classTypedCalls
        for (expression in expressions) SsaBuilder.rewrite(expression) { e ->
            if (e is Expr.Flags && e.kind == FlagKind.CMP && e.operandWidth == 8) {
                val proof = if (isClassConstant(e.a)) collect(e.b)
                    else if (isClassConstant(e.b)) collect(e.a) else null
                if (proof != null) {
                    carriers.addAll(proof.first); pointers.addAll(proof.second); comparisons.add(e)
                }
            }
            null
        }
        for (callArg in classTypedCalls) {
            val proof = collect(callArg)
            if (proof != null) {
                carriers.addAll(proof.first); pointers.addAll(proof.second)
            }
        }
        if (pointers.isEmpty()) return emptySet()
        fun outsideComparison(expression: Expr): Boolean {
            var found = false
            SsaBuilder.rewrite(expression) { e ->
                if (e in comparisons) Expr.Const(0, 1) // validated identity observation, not a Class escape
                else {
                    if (e in pointers || e is Expr.Use && e.value in carriers) found = true
                    null
                }
            }
            return found
        }
        for (value in values) if (value !in carriers &&
            (value.def?.let(::outsideComparison) == true || value.phiInputs?.values?.any(::outsideComparison) == true)) return emptySet()
        if ((observations + escapes).any(::outsideComparison)) return emptySet()
        return pointers
    }
}
