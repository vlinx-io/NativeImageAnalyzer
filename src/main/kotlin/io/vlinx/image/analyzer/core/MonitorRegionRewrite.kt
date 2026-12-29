package io.vlinx.image.analyzer.core

/** Splice a separately proved monitor protocol, preserving captured live values.
 * No memory expression is recomputed across the lock boundary. */
internal object MonitorRegionRewrite {
    fun replace(g: SsaFunction, entry: Long, exit: Long, region: Set<Long>, split: Int,
                call: CorePipeline.ResolvedCall, calls: MutableMap<CallSite, CorePipeline.ResolvedCall>): SsaFunction? {
        val inside = region.flatMap { id ->
            val b = g.blocks.getValue(id)
            (if (id == entry) emptyList() else b.phis) + b.stmts.drop(if (id == entry) split else 0).filterIsInstance<Stmt.Assign>().map { it.value }
        }.toSet()
        val removedCalls = region.flatMap { id -> g.blocks.getValue(id).stmts.drop(if (id == entry) split else 0) }
            .filterIsInstance<Stmt.Call>().map { it.site }.toSet()
        val canonicalizing = hashSetOf<SsaValue>()
        fun canon(e: Expr): Expr = when (e) {
            is Expr.Use -> if (!canonicalizing.add(e.value)) e else try {
                val d = e.value.def
                when (d) {
                    is Expr.Use, is Expr.Entry, is Expr.Const -> canon(d)
                    null -> e.value.phiInputs?.values?.map { canon(it) }?.distinct()?.singleOrNull() ?: e
                    else -> e
                }
            } finally { canonicalizing.remove(e.value) }
            is Expr.Trunc -> {
                val a = canon(e.a)
                if (a.width == e.width) a else if (a is Expr.Ext && a.a.width == e.width) a.a else e.copy(a = a)
            }
            is Expr.Ext -> {
                val a = canon(e.a)
                if (!e.signed && e.width == 8 && a is Expr.Trunc && a.width == 4 && DwordValues.lossless(a.a)) a.a else e.copy(a = a)
            }
            else -> e
        }
        val active = hashSetOf<SsaValue>()
        fun transfer(e: Expr): Expr? = when (e) {
            is Expr.Use -> if (e.value !in inside) canon(e) else {
                val v = e.value
                if (!active.add(v)) null else try {
                    v.def?.let { d -> when (d) {
                        is Expr.Use, is Expr.Entry, is Expr.Const, is Expr.Ext, is Expr.Trunc -> transfer(d)
                        else -> null
                    } } ?: v.phiInputs?.values?.map { transfer(it) }?.distinct()?.singleOrNull()
                } finally { active.remove(v) }
            }
            is Expr.Ext -> transfer(e.a)?.let { canon(e.copy(a = it)) }
            is Expr.Trunc -> transfer(e.a)?.let { canon(e.copy(a = it)) }
            is Expr.CallResult -> e.takeUnless { it.call in removedCalls }
            is Expr.Entry, is Expr.Const -> e
            else -> null
        }
        var valid = true
        fun sub(e: Expr): Expr = SsaBuilder.rewrite(e) { x -> when {
            x is Expr.Use && x.value in inside -> transfer(x).also { if (it == null) valid = false } ?: x
            x is Expr.CallResult && x.call in removedCalls -> { valid = false; x }
            else -> null
        } }
        // Only observations and live definitions matter; stale register state
        // at calls is not a value used by Java, and is cleared after proof.
        val live = hashSetOf<SsaValue>(); val work = ArrayDeque<SsaValue>()
        fun observe(e: Expr) { SsaBuilder.rewrite(e) { x -> if (x is Expr.Use && live.add(x.value)) work.add(x.value); null } }
        for (b in g.blocks.values) for (st in b.stmts) when (st) {
            is Stmt.Store -> { observe(st.target); observe(st.value) }
            is Stmt.Branch -> observe(st.cond)
            is Stmt.Return -> st.env.values.forEach(::observe)
            is Stmt.Intrinsic -> st.args.forEach(::observe)
            is Stmt.Call -> { calls[st.site]?.args?.forEach(::observe); st.site.indirect?.let(::observe) }
            else -> {}
        }
        while (work.isNotEmpty()) { val v = work.removeFirst(); v.def?.let(::observe); v.phiInputs?.values?.forEach(::observe) }
        val phiTransfers = hashMapOf<SsaValue, Expr>()
        val demand = demands(g, calls)
        for (p in g.blocks.getValue(exit).phis.filter { it in live }) {
            val inputs = p.phiInputs!!.filterKeys { it in region }.values.map(::sub)
            if (inputs.isEmpty()) continue
            val distinct = inputs.map(::canon).distinct()
            val chosen = distinct.singleOrNull() ?: run {
                val width = demand[p] ?: 8
                if (width !in 1..4) return null
                val low = distinct.map { canon(Expr.Trunc(it, width)) }.distinct().singleOrNull() ?: return null
                Expr.Ext(low, false, p.width)
            }
            phiTransfers[p] = chosen
        }
        call.args.forEach(::sub)
        val substitutions = hashMapOf<SsaValue, Expr>()
        for (b in g.blocks.values) {
            if (b.start in region && b.start != entry) continue
            for (p in b.phis.filter { it in live }) if (b.start != entry) p.phiInputs!!.values.forEach(::sub)
            for (st in b.stmts.take(if (b.start == entry) split else b.stmts.size)) when (st) {
                is Stmt.Assign -> if (st.value in live) st.value.def?.let { substitutions[st.value] = sub(it) }
                is Stmt.Store -> { sub(st.target); sub(st.value) }
                is Stmt.Branch -> sub(st.cond)
                is Stmt.Return -> st.env.values.forEach(::sub)
                is Stmt.Intrinsic -> st.args.forEach(::sub)
                is Stmt.Call -> { calls[st.site]?.args?.forEach(::sub); st.site.indirect?.let(::sub) }
                else -> {}
            }
        }
        if (!valid) return null
        val blocks = linkedMapOf<Long, SsaBlock>()
        for ((id, old) in g.blocks) {
            if (id in region && id != entry) continue
            val b = SsaBlock(id, old.instructions); b.phis.addAll(old.phis.filter { it in live })
            b.stmts.addAll(if (id == entry) old.stmts.take(split) + Stmt.Call(call.site.address, call.site) else old.stmts)
            b.succ.addAll(if (id == entry) listOf(exit) else old.succ)
            blocks[id] = b
        }
        for (b in blocks.values) {
            for (p in b.phis) {
                p.phiInputs!!.replaceAll { _, e -> sub(e) }
                if (b.start == exit) phiTransfers[p]?.let { p.phiInputs!!.keys.removeAll(region); p.phiInputs!![entry] = it }
            }
            b.stmts.replaceAll { st -> when (st) {
                is Stmt.Assign -> { substitutions[st.value]?.let { st.value.def = it }; st }
                is Stmt.Store -> st.copy(target = sub(st.target), value = sub(st.value))
                is Stmt.Branch -> st.copy(cond = sub(st.cond))
                is Stmt.Return -> st.copy(env = st.env.mapValues { sub(it.value) })
                is Stmt.Intrinsic -> st.copy(args = st.args.map(::sub))
                is Stmt.Call -> {
                    st.site.env = st.site.env.mapValues { (_, e) ->
                        valid = true; val next = sub(e)
                        if (valid) next else Expr.Unknown("removed monitor protocol value", e.width)
                    }
                    st.site.indirect = st.site.indirect?.let(::sub)
                    calls[st.site]?.let { calls[st.site] = it.copy(args = it.args.map(::sub)) }
                    st
                }
                else -> st
            } }
            for (s in b.succ) blocks.getValue(s).pred.add(b.start)
        }
        removedCalls.forEach(calls::remove); calls[call.site] = call
        TailMerge({ false }, { null }, { null }).computeDominators(g.entry, blocks)
        return SsaFunction(g.entry, blocks, g.values.filter { it !in inside }, g.unsupported, g.abi)
    }

    private fun demands(g: SsaFunction, calls: Map<CallSite, CorePipeline.ResolvedCall>): Map<SsaValue, Int> {
        val result = hashMapOf<SsaValue, Int>(); val work = ArrayDeque<Pair<Expr, Int>>()
        fun add(e: Expr, width: Int = e.width) { work.add(e to width) }
        for (b in g.blocks.values) for (st in b.stmts) when (st) {
            is Stmt.Store -> { add(st.target, 8); add(st.value, st.width) }
            is Stmt.Branch -> add(st.cond, 1)
            is Stmt.Return -> st.env.values.forEach { add(it) }
            is Stmt.Call -> { calls[st.site]?.args?.forEach { add(it) }; st.site.indirect?.let { add(it) } }
            is Stmt.Intrinsic -> st.args.forEach { add(it) }
            else -> {}
        }
        while (work.isNotEmpty()) {
            val (e, need) = work.removeFirst()
            when (e) {
                is Expr.Use -> if (need > (result[e.value] ?: -1)) {
                    result[e.value] = need; e.value.def?.let { add(it, need) }; e.value.phiInputs?.values?.forEach { add(it, need) }
                }
                is Expr.Trunc -> add(e.a, minOf(need, e.width))
                is Expr.Ext -> add(e.a, minOf(need, e.a.width))
                is Expr.Binary -> if (e.op in setOf(BinOp.ADD, BinOp.SUB, BinOp.MUL, BinOp.AND, BinOp.OR, BinOp.XOR)) {
                    add(e.a, need); add(e.b, need)
                } else { add(e.a); add(e.b) }
                is Expr.Flags -> { add(e.a, e.operandWidth); add(e.b, e.operandWidth) }
                else -> SsaBuilder.rewrite(e) { x -> if (x !== e) { add(x); Expr.Const(0, x.width) } else null }
            }
        }
        return result
    }
}
