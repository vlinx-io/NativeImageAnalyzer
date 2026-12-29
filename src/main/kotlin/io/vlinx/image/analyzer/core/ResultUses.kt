package io.vlinx.image.analyzer.core

/** Returning a call's register unchanged is forwarding, not an independent use.
 * Follow callers until a real consumer is found. An unobserved caller remains
 * unknown; recursive forwarding alone does not manufacture a consumer.
 */
internal object ResultUses {
    data class Observation(val site: CallSite, val used: Boolean, val forwarded: Boolean)

    /** A failed high-level rewrite must not hide independent native call uses.
     * This deliberately counts even dead expression copies as uses: before
     * pruning, a false positive only prevents proving a discarded result.
     * Null inputs mean an unresolved invocation, whose entire environment is
     * retained. No argument or nominal type facts are inferred here.
     */
    fun conservative(ssa: SsaFunction, isMain: Boolean,
                     inputs: (CallSite) -> List<Expr>?): List<Observation> {
        if (ssa.unsupported.isNotEmpty()) return emptyList()
        val real = ArrayList<Pair<Expr, Int>>()
        val returns = ArrayList<Pair<Expr, Int>>()
        val observed = LinkedHashSet<CallSite>()
        fun use(e: Expr, width: Int = e.width) { real.add(e to width) }
        for (block in ssa.blocks.values) for (st in block.stmts) when (st) {
            is Stmt.Assign -> st.value.def?.takeUnless { it is Expr.CallResult }?.let { use(it) }
            is Stmt.Store -> { use(st.target, 8); use(st.value, st.width) }
            is Stmt.Branch -> use(st.cond)
            is Stmt.Intrinsic -> st.args.forEach { use(it) }
            is Stmt.Call -> {
                observed.add(st.site)
                (inputs(st.site) ?: st.site.env.values).forEach { use(it) }
                st.site.indirect?.let { use(it, 8) }
            }
            is Stmt.Return -> if (!isMain) for (loc in listOf(ssa.abi.intRetLoc, ssa.abi.fpRetLoc))
                st.env[loc]?.let { returns.add(it to 8) }
            is Stmt.Terminate -> {}
        }
        val used = calls(real)
        val forwarded = calls(returns)
        return observed.map { Observation(it, it in used, it in forwarded) }
    }

    /** Trace only demanded bits. The preserved upper lanes of a scalar SSE
     * write must not turn a preceding void call into a result producer. */
    fun calls(roots: List<Pair<Expr, Int>>): Set<CallSite> {
        val pending = ArrayDeque(roots)
        val seen = HashMap<SsaValue, Int>()
        val result = HashSet<CallSite>()
        fun add(e: Expr, width: Int) { pending.add(e to width) }
        while (pending.isNotEmpty()) {
            val (e, width) = pending.removeFirst()
            when (e) {
                // Flags have width zero but still carry a real dependency.
                is Expr.Use -> if (width > (seen[e.value] ?: -1)) {
                    seen[e.value] = width
                    e.value.def?.let { add(it, width) }
                        ?: e.value.phiInputs?.values?.forEach { add(it, width) }
                }
                is Expr.CallResult -> result.add(e.call)
                is Expr.Trunc -> add(e.a, minOf(width, e.width))
                is Expr.Ext -> add(e.a, minOf(width, e.a.width))
                is Expr.Insert -> {
                    if (width > e.b.width) add(e.a, e.width)
                    add(e.b, minOf(width, e.b.width))
                }
                else -> SsaBuilder.rewrite(e) { child ->
                    if (child !== e) {
                        add(child, child.width)
                        // Stop this rewrite here; the worklist handles children.
                        Expr.Const(0, child.width)
                    } else null
                }
            }
        }
        return result
    }

    fun unused(target: Long, direct: (Long) -> Set<Boolean>, forwardedTo: (Long) -> Set<Long>,
               discarded: (Long) -> Boolean): Boolean {
        val pending = ArrayDeque(listOf(target))
        val seen = HashSet<Long>()
        var anchored = false
        while (pending.isNotEmpty()) {
            val method = pending.removeFirst()
            if (!seen.add(method)) continue
            val uses = direct(method)
            if (uses.isEmpty() || true in uses) return false
            anchored = anchored || discarded(method)
            pending.addAll(forwardedTo(method))
        }
        // During fact collection a recursive method may be seen before its
        // external callers. The cycle alone cannot establish an unused result.
        return anchored
    }
}
