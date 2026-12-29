package io.vlinx.image.analyzer.core

/** Sparse conditional propagation after an independently proved local memory invariant. */
internal object LocalConstants {
    private sealed interface Value {
        data object Bottom : Value
        data object Unknown : Value
        data class Known(val expression: Expr) : Value
    }

    fun fold(ssa: SsaFunction, zeroLoads: Set<Expr.Load>): Map<Long, Long> {
        if (zeroLoads.isEmpty()) return emptyMap()
        val values = hashMapOf<SsaValue, Value>()
        val edges = hashSetOf<Pair<Long, Long>>()
        val reachable = hashSetOf(ssa.entry)
        val heap = Expr.Entry(ssa.abi.heapBaseLoc, 8)
        fun join(a: Value, b: Value): Value = when {
            a == Value.Bottom -> b
            b == Value.Bottom || a == b -> a
            else -> Value.Unknown
        }
        fun evaluate(e: Expr): Value {
            when (e) {
                is Expr.Use -> return values[e.value] ?: Value.Bottom
                is Expr.Const -> return Value.Known(e)
                is Expr.Entry -> return if (e == heap) Value.Known(e) else Value.Unknown
                is Expr.Load -> return if (e in zeroLoads) Value.Known(Expr.Const(0, e.width)) else Value.Unknown
                is Expr.BoolToInt -> {
                    val condition = evaluate(e.cond)
                    val k = (condition as? Value.Known)?.expression as? Expr.Const
                    return if (k != null) Value.Known(Expr.Const(if (k.value != 0L) 1 else 0, e.width)) else condition
                }
                is Expr.Select -> {
                    val condition = evaluate(e.cond)
                    if (condition == Value.Bottom) return condition
                    val k = (condition as? Value.Known)?.expression as? Expr.Const
                    return if (k != null) evaluate(if (k.value != 0L) e.yes else e.no)
                        else join(evaluate(e.yes), evaluate(e.no))
                }
                is Expr.CallResult, is Expr.Caught, is Expr.Read, is Expr.Apply -> return Value.Unknown
                else -> {}
            }
            var state: Value = Value.Known(e)
            val substituted = SsaBuilder.rewrite(e) { n -> if (n === e) null else {
                when (val value = evaluate(n)) {
                    Value.Bottom -> { if (state != Value.Unknown) state = Value.Bottom; n }
                    Value.Unknown -> { state = Value.Unknown; n }
                    is Value.Known -> value.expression
                }
            } }
            if (state !is Value.Known) return state
            if (substituted is Expr.Flags) return Value.Known(substituted)
            if (substituted is Expr.Cond) {
                val f = substituted.flags as? Expr.Flags ?: return Value.Unknown
                val w = f.operandWidth
                if (f.kind == FlagKind.CMP && w == 8 && f.a == heap && f.b == heap && substituted.cc in setOf(Cc.E, Cc.NE))
                    return Value.Known(Expr.Const(if (substituted.cc == Cc.E) 1 else 0, 1))
                val ac = f.a as? Expr.Const ?: return Value.Unknown
                val bc = f.b as? Expr.Const ?: return Value.Unknown
                if (f.kind !in setOf(FlagKind.CMP, FlagKind.TEST) || w !in setOf(1, 2, 4, 8)) return Value.Unknown
                val a = SsaBuilder.truncate(ac.value, w); val b = SsaBuilder.truncate(bc.value, w)
                val r = SsaBuilder.truncate(if (f.kind == FlagKind.CMP) a - b else a and b, w)
                val mask = if (w == 8) -1L else (1L shl (8 * w)) - 1
                val z = r == 0L; val s = r < 0
                val c = f.kind == FlagKind.CMP && java.lang.Long.compareUnsigned(a and mask, b and mask) < 0
                val o = f.kind == FlagKind.CMP && ((a < 0) != (b < 0)) && ((r < 0) != (a < 0))
                val result = when (substituted.cc) {
                    Cc.E -> z; Cc.NE -> !z; Cc.S -> s; Cc.NS -> !s
                    Cc.L -> s != o; Cc.GE -> s == o; Cc.LE -> z || s != o; Cc.G -> !z && s == o
                    Cc.B -> c; Cc.AE -> !c; Cc.BE -> c || z; Cc.A -> !c && !z
                    else -> return Value.Unknown
                }
                return Value.Known(Expr.Const(if (result) 1 else 0, 1))
            }
            if (substituted is Expr.Binary && substituted.width == 8) {
                if (substituted.op == BinOp.SUB && substituted.a == heap && substituted.b == heap)
                    return Value.Known(Expr.Const(0, 8))
                if (substituted.op == BinOp.ADD && substituted.a == heap && substituted.b == Expr.Const(0, 8)) return Value.Known(heap)
            }
            val simplified = SsaBuilder.simplify(substituted)
            return if (simplified is Expr.Const || simplified == heap) Value.Known(simplified) else Value.Unknown
        }
        var changed: Boolean
        do {
            changed = false
            fun assign(v: SsaValue, next: Value) {
                val old = values[v] ?: Value.Bottom
                val merged = join(old, next)
                if (old != merged) { values[v] = merged; changed = true }
            }
            for (b in ssa.blocks.values) if (b.start in reachable) {
                for (v in b.phis) assign(v, v.phiInputs!!.filterKeys { it to b.start in edges }.values
                    .fold<Expr, Value>(Value.Bottom) { a, e -> join(a, evaluate(e)) })
                for (st in b.stmts) if (st is Stmt.Assign) assign(st.value, evaluate(st.value.def!!))
                val branch = b.stmts.lastOrNull() as? Stmt.Branch
                val condition = branch?.let { evaluate(it.cond) }
                val k = (condition as? Value.Known)?.expression as? Expr.Const
                val successors = when {
                    condition == Value.Bottom -> emptyList()
                    k != null -> listOf(if (k.value != 0L) branch!!.taken else branch!!.fallthrough)
                    else -> b.succ.toList()
                }
                for (next in successors) if (next in b.succ) {
                    if (edges.add(b.start to next)) changed = true
                    if (reachable.add(next)) changed = true
                }
            }
        } while (changed)
        val forced = ssa.blocks.values.filter { it.start in reachable }.mapNotNull { b ->
            val branch = b.stmts.lastOrNull() as? Stmt.Branch ?: return@mapNotNull null
            val k = (evaluate(branch.cond) as? Value.Known)?.expression as? Expr.Const ?: return@mapNotNull null
            b.start to if (k.value != 0L) branch.taken else branch.fallthrough
        }.toMap()
        fun replace(e: Expr): Expr = SsaBuilder.rewrite(e) { n ->
            if (n is Expr.Select) {
                val condition = (evaluate(n.cond) as? Value.Known)?.expression as? Expr.Const
                if (condition != null) return@rewrite replace(if (condition.value != 0L) n.yes else n.no)
            }
            // The emitter expects conditions, not integer literals, in Select
            // and BoolToInt. A known selection is handled above as a whole.
            if (n is Expr.Cond) return@rewrite n
            val k = (evaluate(n) as? Value.Known)?.expression
            k?.takeIf { it is Expr.Const || it == heap }
        }
        for (v in ssa.values) {
            v.def = v.def?.let(::replace)
            v.phiInputs?.replaceAll { _, e -> replace(e) }
        }
        for (b in ssa.blocks.values) b.stmts.replaceAll { st -> when (st) {
            is Stmt.Store -> st.copy(target = replace(st.target), value = replace(st.value))
            is Stmt.Return -> st.copy(env = st.env.mapValues { replace(it.value) })
            // Branches retain their comparison form; forced edges carry the proof.
            else -> st
        } }
        return forced
    }
}
