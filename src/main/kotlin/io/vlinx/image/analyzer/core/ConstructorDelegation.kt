package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** An external ancestor initializer may follow only private allocation zeroing.
 * Java's super(...) must run before all surviving user writes and observations. */
internal object ConstructorDelegation {
    /** Types converge across passes; one native initializer remains one bridge.
     * Distinct native targets (including overloads) must remain independent. */
    class Bridges {
        private val entries = linkedMapOf<Pair<String, Long>, Triple<String, String, List<String>>>()
        fun record(owner: String, target: Long, next: String, parent: String, params: List<String>): Boolean {
            val value = Triple(next, parent, params.toList())
            return entries.put(owner to target, value) != value
        }
        fun members(owner: String): List<String> = entries.filterKeys { it.first == owner }.values
            .flatMap { (next, parent, params) -> ConstructorDelegation.members(owner, next, parent, params) }.distinct()
    }

    /** The external callee is independently identified by its native target;
     * only the intervening inlined constructors must occur in the caller stack. */
    fun inlineChain(chain: List<String>, stack: List<ResolvedInlineFrame>): Boolean {
        if (chain.isEmpty()) return false
        val expected = chain.reversed()
        return stack.indices.any { start -> start + expected.size <= stack.size && expected.indices.all { i ->
            stack[start + i].let { it.methodName == "<init>" && it.className == expected[i] }
        } }
    }

    fun zeros(ssa: SsaFunction, allocation: CallSite, target: Stmt.Call, size: Int,
              base: (Expr) -> Expr?, offset: (Expr) -> Long?,
              zero: (Expr, Int) -> Boolean): List<Stmt.Store>? {
        val prior = InitializationWindow.prior(ssa.blocks, ssa.blocks.keys, target, allocation) {
            ssa.blocks.getValue(it).succ.toList()
        } ?: return null
        val roots = ExpressionRoots()
        fun owned(e: Expr) = (base(e)?.let(roots::resolve) as? Expr.CallResult)?.call === allocation
        // The backwards window alone does not exclude loops. Require a single
        // straight path from allocation to call, including empty copy blocks.
        val home = ssa.blocks.values.singleOrNull { b -> b.stmts.any { it is Stmt.Call && it.site === allocation } } ?: return null
        val end = ssa.blocks.values.singleOrNull { b -> b.stmts.any { it === target } } ?: return null
        if (home === end && home.stmts.indexOfFirst { it is Stmt.Call && it.site === allocation } >=
            home.stmts.indexOfFirst { it === target }) return null
        var at = home.start
        val visited = hashSetOf<Long>()
        while (at != end.start) {
            if (!visited.add(at)) return null
            val next = ssa.blocks.getValue(at).succ.singleOrNull() ?: return null
            val block = ssa.blocks[next] ?: return null
            if (block.pred != setOf(at)) return null
            at = next
        }
        val stores = arrayListOf<Stmt.Store>()
        fun zeroStore(st: Stmt.Store): Boolean {
            val off = offset(st.target) ?: return false
            return owned(st.target) && off >= 4 && st.width > 0 && off <= size.toLong() - st.width && zero(st.value, st.width)
        }
        for (point in prior) when (val st = point.statement) {
            is Stmt.Store -> {
                if (!zeroStore(st)) return null
                stores.add(st)
            }
            is Stmt.Assign -> {
                if (st.value.def?.let(::observable) == true &&
                    !PreSuperLoads.isHoistable(st, prior, allocation, ::zeroStore)) return null
            }
            else -> return null
        }
        return stores
    }

    fun observable(expression: Expr): Boolean {
        var effect = false
        SsaBuilder.rewrite(expression) { e ->
            if (e is Expr.Load || e is Expr.Apply || e is Expr.Read ||
                e is Expr.Binary && e.op in setOf(BinOp.SDIV, BinOp.SREM, BinOp.UDIV, BinOp.UREM)) effect = true
            null
        }
        return effect
    }

    private fun marker(parent: String) = "nia\$Super_" + parent.toByteArray(Charsets.UTF_8).joinToString("") { "%02x".format(it.toInt() and 255) }

    fun allocation(owner: String, parent: String, args: List<String>): String =
        "new $owner(" + (listOf("($owner.${marker(parent)}) null") + args).joinToString() + ")"

    fun delegation(owner: String, parent: String, args: List<String>): String =
        "this(" + (listOf("($owner.${marker(parent)}) null") + args).joinToString() + ");"

    /** A lifted Java constructor delegation cannot depend on preceding locals. */
    fun argument(e: Expr): Expr? {
        val x = ExpressionRoots().resolve(e)
        return when (x) {
            is Expr.Entry, is Expr.Const -> x
            is Expr.Ext -> argument(x.a)?.let { x.copy(a = it) }
            is Expr.Trunc -> argument(x.a)?.let { x.copy(a = it) }
            else -> null
        }
    }

    fun members(owner: String, next: String, parent: String, params: List<String>): List<String> {
        val marker = marker(parent)
        val args = params.indices.map { "arg$it" }
        val forwarded = if (next == parent) args else listOf("($next.$marker) null") + args
        return listOf("public static final class $marker {}",
            "public ${owner.substringAfterLast('.')}($marker unused" +
                params.mapIndexed { i, t -> ", $t arg$i" }.joinToString("") +
                ") { super(${forwarded.joinToString()}); }")
    }
}
