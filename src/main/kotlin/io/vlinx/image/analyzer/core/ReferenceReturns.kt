package io.vlinx.image.analyzer.core

/** Reference return bounds proved by successful native type checks and exact
 * result forwarding. A caller's expected type is deliberately not evidence. */
internal object ReferenceReturns {
    data class Check(val value: Expr, val type: String, val success: Long)

    fun type(target: Long, function: (Long) -> SsaFunction?,
             checkedType: (Long, Int, Int) -> String?, common: (Collection<String>) -> String?,
             allocatedType: (Long) -> String? = { null }): String? {
        val active = HashSet<Long>()
        val cache = HashMap<Long, String?>()
        val visited = HashSet<Long>()
        fun method(address: Long): String? {
            if (cache.containsKey(address)) return cache[address]
            visited.add(address)
            if (visited.size > 64) return null
            if (active.size >= 32 || !active.add(address)) return null
            try {
                // This callback proves all native exits, including the TLAB
                // fast and slow paths. A single allocation site is insufficient.
                allocatedType(address)?.let { cache[address] = it; return it }
                val f = function(address) ?: return null
                if (f.unsupported.isNotEmpty()) return null
                val roots = ExpressionRoots()
                fun reach(start: Long, excluded: Pair<Long, Long>? = null): Set<Long> {
                    val found = HashSet<Long>(); val todo = ArrayDeque(listOf(start))
                    while (todo.isNotEmpty()) {
                        val at = todo.removeLast()
                        if (found.add(at)) f.blocks[at]?.succ?.filter { at to it != excluded }?.let(todo::addAll)
                    }
                    return found
                }
                // A single passed guard in a previous loop iteration is not a
                // proof about a later dynamic instance of the same SSA call.
                val acyclic = f.blocks.values.none { b -> b.succ.any { b.start in reach(it) } }
                val guards = if (!acyclic) emptyList() else f.blocks.values.flatMap { b ->
                    b.stmts.filterIsInstance<Stmt.Branch>().mapNotNull { branch ->
                        check(branch, checkedType)?.let { Triple(it, b.start, reach(f.entry, b.start to it.success)) }
                    }
                }
                val seen = HashSet<Pair<SsaValue, Long>>()
                fun bound(value: Expr, block: Long, depth: Int = 0, edgeTo: Long? = null): Set<String>? {
                    if (depth >= 128 || value.width != 8) return null
                    val e = roots.resolve(value)
                    if (TargetAbi.isHeapBaseEntry(e)) return emptySet()
                    for ((guard, guardBlock, bypass) in guards)
                        if ((block !in bypass || block == guardBlock && edgeTo == guard.success) &&
                            ObjectIdentity.same(guard.value, e)) return setOf(guard.type)
                    return when (e) {
                        is Expr.Use -> {
                            if (!seen.add(e.value to block)) return null
                            try {
                                val inputs = e.value.phiInputs ?: return null
                                if (inputs.isEmpty()) return null
                                val types = linkedSetOf<String>()
                                for ((predecessor, input) in inputs) types.addAll(bound(input, predecessor, depth + 1, e.value.block) ?: return null)
                                types
                            } finally { seen.remove(e.value to block) }
                        }
                        is Expr.CallResult -> if (TargetAbi.isIntReturn(e.loc))
                            e.call.target?.let(::method)?.let(::setOf) else null
                        is Expr.Select -> {
                            val yes = bound(e.yes, block, depth + 1, edgeTo) ?: return null
                            val no = bound(e.no, block, depth + 1, edgeTo) ?: return null
                            yes + no
                        }
                        else -> null
                    }
                }
                val types = linkedSetOf<String>()
                var returns = 0
                for (b in f.blocks.values) for (ret in b.stmts.filterIsInstance<Stmt.Return>()) {
                    returns++
                    types.addAll(bound(TargetAbi.intReturn(ret.env) ?: return null, b.start) ?: return null)
                }
                return (if (returns > 0 && types.isNotEmpty()) common(types) else null).also { cache[address] = it }
            } finally { active.remove(address) }
        }
        return method(target)
    }

    /** Only the u16 hub-slot range check used by the image's own type tables.
     * Narrowing below the meaningful bit width and signed extensions fail. */
    internal fun check(branch: Stmt.Branch, target: (Long, Int, Int) -> String?): Check? {
        if (branch.taken == branch.fallthrough) return null
        val roots = ExpressionRoots()
        fun low(value: Expr, bits: Int): Expr? {
            var e = roots.resolve(value)
            var steps = 0
            while (e is Expr.Ext || e is Expr.Trunc) {
                if (++steps > 32 || e.width < bits) return null
                e = when (e) {
                    is Expr.Ext -> if (!e.signed) roots.resolve(e.a) else return null
                    is Expr.Trunc -> roots.resolve(e.a)
                    else -> return null
                }
            }
            return e.takeIf { it.width >= bits }
        }
        val c = roots.resolve(branch.cond) as? Expr.Cond ?: return null
        if (c.cc !in setOf(Cc.B, Cc.AE)) return null
        val flags = roots.resolve(c.flags) as? Expr.Flags ?: return null
        if (flags.kind != FlagKind.CMP || flags.operandWidth != 4) return null
        val range = (roots.resolve(flags.b) as? Expr.Const)?.value?.toInt() ?: return null
        val diff = low(flags.a, 4) as? Expr.Binary ?: return null
        val ka = (roots.resolve(diff.a) as? Expr.Const)?.value
        val kb = (roots.resolve(diff.b) as? Expr.Const)?.value
        val (slotExpr, start) = when {
            diff.op == BinOp.ADD && kb != null -> diff.a to -kb.toInt()
            diff.op == BinOp.ADD && ka != null -> diff.b to -ka.toInt()
            diff.op == BinOp.SUB && kb != null -> diff.a to kb.toInt()
            else -> return null
        }
        // The slot is unsigned 16-bit; its zero extension is allowed before
        // the 32-bit subtraction, and ARM64 may load 4 bytes then narrow to u16 (`uxth`).
        var slotVal = roots.resolve(slotExpr)
        var narrowedTo2 = false
        var slotSteps = 0
        while (true) {
            if (++slotSteps > 32 || slotVal.width < 2) return null
            slotVal = when (val cur = slotVal) {
                is Expr.Ext -> if (!cur.signed) roots.resolve(cur.a) else return null
                is Expr.Trunc -> { if (cur.width == 2) narrowedTo2 = true; roots.resolve(cur.a) }
                is Expr.Binary -> if (cur.op == BinOp.AND) {
                    val ca = (roots.resolve(cur.a) as? Expr.Const)?.value
                    val cb = (roots.resolve(cur.b) as? Expr.Const)?.value
                    when {
                        cb == 0xffffL -> { narrowedTo2 = true; roots.resolve(cur.a) }
                        ca == 0xffffL -> { narrowedTo2 = true; roots.resolve(cur.b) }
                        else -> break
                    }
                } else break
                else -> break
            }
        }
        val load = slotVal as? Expr.Load ?: return null
        if (load.width != 2 && !(load.width == 4 && narrowedTo2)) return null
        val terms = ArrayList<Expr>()
        fun flat(value: Expr) {
            val e = roots.resolve(value)
            if (e is Expr.Binary && e.op == BinOp.ADD && e.width == 8) { flat(e.a); flat(e.b) } else terms.add(e)
        }
        flat(load.address)
        if (terms.count { TargetAbi.isHeapBaseEntry(it) } != 1) return null
        val constants = terms.filterIsInstance<Expr.Const>()
        val scaled = terms.filterIsInstance<Expr.Binary>().singleOrNull() ?: return null
        if (terms.size != constants.size + 2 || scaled.op != BinOp.MUL || scaled.width != 8 ||
            roots.resolve(scaled.b) != Expr.Const(8, 8)) return null
        val shift = low(scaled.a, 4) as? Expr.Binary ?: return null
        if (shift.op != BinOp.SHR || (roots.resolve(shift.b) as? Expr.Const)?.value != 5L) return null
        val header = low(shift.a, 4) as? Expr.Load ?: return null
        if (header.width != 4 || header.address.width != 8) return null
        val type = target(constants.sumOf { it.value }, start, range) ?: return null
        return Check(header.address, type, if (c.cc == Cc.B) branch.taken else branch.fallthrough)
    }
}
