package io.vlinx.image.analyzer.core

/** Exact hub equality may compare decoded image pointers instead of compressed words. */
internal object HubPointers {
    fun objectOf(expression: Expr): Expr? {
        val roots = ExpressionRoots()
        fun root(e: Expr) = roots.resolve(e)
        fun word(e: Expr): Expr? {
            fun unwrap(value: Expr): Expr {
                var x = root(value)
                val seen = HashSet<Expr>()
                while (seen.add(x)) x = when {
                    x is Expr.Ext && !x.signed && x.a.width >= 4 -> root(x.a)
                    x is Expr.Trunc && x.width >= 4 -> root(x.a)
                    else -> return x
                }
                return x
            }
            val shift = unwrap(e) as? Expr.Binary ?: return null
            if (shift.op != BinOp.SHR || shift.width !in setOf(4, 8) ||
                (root(shift.b) as? Expr.Const)?.value != 5L) return null
            val load = unwrap(shift.a) as? Expr.Load ?: return null
            return load.address.takeIf { load.width == 4 }
        }
        val add = root(expression) as? Expr.Binary ?: return null
        if (add.op != BinOp.ADD || add.width != 8) return null
        val a = root(add.a); val b = root(add.b)
        val scaled = (if (TargetAbi.isHeapBaseEntry(a)) b else if (TargetAbi.isHeapBaseEntry(b)) a else return null) as? Expr.Binary ?: return null
        if (scaled.op != BinOp.MUL || scaled.width != 8) return null
        val left = root(scaled.a); val right = root(scaled.b)
        return when {
            right == Expr.Const(8, 8) -> word(left)
            left == Expr.Const(8, 8) -> word(right)
            else -> null
        }
    }

    private fun imageOffset(expression: Expr): Long? {
        val roots = ExpressionRoots()
        val add = roots.resolve(expression) as? Expr.Binary ?: return null
        if (add.op != BinOp.ADD || add.width != 8) return null
        val a = roots.resolve(add.a); val b = roots.resolve(add.b)
        val constant = (if (TargetAbi.isHeapBaseEntry(a)) b else if (TargetAbi.isHeapBaseEntry(b)) a else return null) as? Expr.Const ?: return null
        return constant.value.takeIf { constant.width == 8 && it >= 0 && it % 8 == 0L }
    }

    /** The caller must verify that the offset names an actual hub in this image. */
    fun comparison(flags: Expr.Flags): Pair<Expr, Long>? {
        if (flags.kind != FlagKind.CMP || flags.operandWidth != 8) return null
        fun match(value: Expr, constant: Expr): Pair<Expr, Long>? {
            val obj = objectOf(value) ?: return null
            return obj to (imageOffset(constant) ?: return null)
        }
        return match(flags.a, flags.b) ?: match(flags.b, flags.a)
    }

    /** Equality with a nonzero hub rules out heap-base sentinel phi inputs.
     * This supplies only a positive guard, never a general comparison rewrite. */
    fun positiveComparison(flags: Expr.Flags): Pair<Expr, Long>? {
        if (flags.kind != FlagKind.CMP || flags.operandWidth != 8) return null
        fun match(value: Expr, constant: Expr): Pair<Expr, Long>? {
            val offset = imageOffset(constant)?.takeIf { it > 0 } ?: return null
            val roots = ExpressionRoots()
            val active = HashSet<SsaValue>()
            val complete = HashMap<SsaValue, Boolean>()
            val objects = LinkedHashSet<Expr>()
            var sawSentinel = false
            fun visit(expression: Expr, depth: Int): Boolean {
                if (depth > 64) return false
                val root = roots.resolve(expression)
                if (TargetAbi.isHeapBaseEntry(root)) { sawSentinel = true; return true }
                objectOf(root)?.let { objects.add(ReferenceGuards.key(it)); return true }
                val phi = (root as? Expr.Use)?.value?.takeIf { it.isPhi } ?: return false
                complete[phi]?.let { return it }
                if (!active.add(phi)) return false
                try {
                    val inputs = phi.phiInputs!!.values
                    val valid = inputs.isNotEmpty() && inputs.all { visit(it, depth + 1) }
                    complete[phi] = valid
                    return valid
                } finally { active.remove(phi) }
            }
            if (!visit(value, 0) || !sawSentinel) return null
            return (objects.singleOrNull() ?: return null) to offset
        }
        return match(flags.a, flags.b) ?: match(flags.b, flags.a)
    }


    /** The edge must distinguish equality from inequality before it proves a type. */
    fun positiveGuard(branch: Stmt.Branch): Triple<Expr, Long, Long>? {
        if (branch.taken == branch.fallthrough) return null
        val roots = ExpressionRoots()
        val condition = roots.resolve(branch.cond) as? Expr.Cond ?: return null
        if (condition.cc !in setOf(Cc.E, Cc.NE)) return null
        val flags = roots.resolve(condition.flags) as? Expr.Flags ?: return null
        val (obj, offset) = positiveComparison(flags) ?: return null
        val equal = if (condition.cc == Cc.E) branch.taken else branch.fallthrough
        return Triple(obj, offset, equal)
    }

}
