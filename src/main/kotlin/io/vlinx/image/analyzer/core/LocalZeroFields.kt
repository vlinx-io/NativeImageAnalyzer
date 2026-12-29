package io.vlinx.image.analyzer.core

/** Zero invariants of fresh, unescaped objects. No nominal field type is inferred. */
internal object LocalZeroFields {
    private data class Slot(val allocation: CallSite, val offset: Long, val width: Int)

    fun loads(ssa: SsaFunction, allocations: Set<CallSite>, arguments: (CallSite) -> List<Expr>): Set<Expr.Load> {
        if (allocations.isEmpty()) return emptySet()
        val roots = ExpressionRoots()
        // A field load does not expose its receiver. Storing any allocation
        // elsewhere, however, excludes that allocation from this local proof.
        fun aliases(e: Expr): Set<CallSite> {
            val seen = hashSetOf<SsaValue>(); val out = hashSetOf<CallSite>()
            fun visit(x: Expr) {
                when (x) {
                    is Expr.Use -> if (seen.add(x.value)) {
                        x.value.def?.let(::visit) ?: x.value.phiInputs?.values?.forEach(::visit)
                    }
                    is Expr.Load -> {}
                    is Expr.CallResult -> if (TargetAbi.isIntReturn(x.loc) && x.call in allocations) out.add(x.call)
                    else -> SsaBuilder.rewrite(x) { n -> if (n !== x) { visit(n); n } else null }
                }
            }
            visit(e); return out
        }
        fun owners(e: Expr): Set<CallSite>? {
            val seen = hashSetOf<SsaValue>(); val out = hashSetOf<CallSite>()
            fun visit(x: Expr): Boolean = when (x) {
                is Expr.Use -> !seen.add(x.value) || (x.value.def?.let(::visit)
                    ?: x.value.phiInputs?.values?.takeIf { it.isNotEmpty() }?.all(::visit) ?: false)
                is Expr.CallResult -> (TargetAbi.isIntReturn(x.loc) && x.call in allocations).also { if (it) out.add(x.call) }
                else -> false
            }
            return out.takeIf { visit(e) && out.isNotEmpty() }
        }
        fun slots(e: Expr, width: Int): Set<Slot>? {
            var base = roots.resolve(e); var offset = 0L
            while (base is Expr.Binary && base.op == BinOp.ADD && base.width == 8) {
                val a = roots.resolve(base.a); val b = roots.resolve(base.b)
                when {
                    b is Expr.Const -> { offset += b.value; base = a }
                    a is Expr.Const -> { offset += a.value; base = b }
                    else -> return null
                }
            }
            if (offset < 4 || offset > Int.MAX_VALUE || width !in setOf(1, 2, 4, 8)) return null
            return owners(base)?.mapTo(hashSetOf()) { Slot(it, offset, width) }
        }
        val escaped = hashSetOf<CallSite>()
        val stores = arrayListOf<Stmt.Store>()
        val reads = linkedMapOf<Expr.Load, Set<Slot>>()
        fun read(e: Expr) { SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Load) slots(n.address, n.width)?.let { reads[n] = it }
            null
        } }
        for (block in ssa.blocks.values) {
            block.phis.forEach { it.phiInputs!!.values.forEach(::read) }
            for (st in block.stmts) when (st) {
                is Stmt.Assign -> st.value.def?.let(::read)
                is Stmt.Store -> {
                    stores.add(st); escaped.addAll(aliases(st.value))
                    if (slots(st.target, st.width) == null) escaped.addAll(aliases(st.target))
                    read(st.target); read(st.value)
                }
                is Stmt.Call -> {
                    arguments(st.site).forEach { escaped.addAll(aliases(it)) }
                    st.site.indirect?.let { escaped.addAll(aliases(it)) }
                }
                is Stmt.Return -> st.env.values.forEach { escaped.addAll(aliases(it)) }
                is Stmt.Intrinsic -> st.args.forEach { escaped.addAll(aliases(it)) }
                is Stmt.Branch -> read(st.cond)
                else -> {}
            }
        }
        val candidates = reads.values.flatten().filterTo(hashSetOf()) { it.allocation !in escaped }
        val heap = Expr.Entry(ssa.abi.heapBaseLoc, 8)
        fun zero(e: Expr, decoded: Boolean, seen: MutableSet<Pair<SsaValue, Boolean>>): Boolean {
            if (e is Expr.Use) {
                if (!seen.add(e.value to decoded)) return true // inductive copy cycle
                return e.value.def?.let { zero(it, decoded, seen) }
                    ?: e.value.phiInputs?.values?.takeIf { it.isNotEmpty() }?.all { zero(it, decoded, seen) } ?: false
            }
            if (decoded && e == heap) return true
            if (!decoded && e is Expr.Const) return e.value == 0L
            if (!decoded && e is Expr.Load) return reads[e]?.all { it in candidates } == true
            if (!decoded && e is Expr.Ext) return zero(e.a, false, seen)
            if (!decoded && e is Expr.Trunc) return zero(e.a, false, seen)
            if (e is Expr.Select) return zero(e.yes, decoded, seen) && zero(e.no, decoded, seen)
            val x = roots.resolve(e) as? Expr.Binary ?: return false
            if (x.width != 8) return false
            if (decoded && x.op == BinOp.ADD && roots.resolve(x.a) == heap) {
                val scaled = roots.resolve(x.b) as? Expr.Binary ?: return false
                return scaled.op == BinOp.MUL && scaled.width == 8 && roots.resolve(scaled.b) == Expr.Const(8, 8) && zero(scaled.a, false, seen)
            }
            if (!decoded && x.op == BinOp.SHR && roots.resolve(x.b) == Expr.Const(3, 8)) {
                val sub = roots.resolve(x.a) as? Expr.Binary ?: return false
                return sub.op == BinOp.SUB && sub.width == 8 && roots.resolve(sub.b) == heap && zero(sub.a, true, seen)
            }
            return false
        }
        // All allocations begin zeroed. Retain only slots whose every possible
        // overlapping write preserves zero under the same invariant. Removing
        // one slot can invalidate another; iterate to a fixed point.
        do {
            val removed = candidates.filter { slot -> stores.any { st ->
                val targets = slots(st.target, st.width).orEmpty()
                targets.any { it.allocation == slot.allocation && it.offset < slot.offset + slot.width && slot.offset < it.offset + it.width } &&
                    !zero(st.value, false, hashSetOf())
            } }
            candidates.removeAll(removed.toSet())
        } while (removed.isNotEmpty())
        return reads.filterValues { slots -> slots.all { it in candidates } }.keys
    }
}
