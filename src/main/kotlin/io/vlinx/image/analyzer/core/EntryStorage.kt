package io.vlinx.image.analyzer.core

/** A read-only storage contract for an entry reference with no nominal type evidence.
 * It cannot escape, be stored, participate in identity/type tests, or expose reference
 * fields. This proves the accesses needed by the method, not the original Java class. */
internal object EntryStorage {
    fun prove(ssa: SsaFunction, location: Loc, calls: (CallSite) -> Collection<Expr>,
              returns: (Stmt.Return) -> Collection<Expr>,
              kinds: (Expr.Load) -> Set<String>): List<StructuralFields.Slot>? {
        val key = "entry" to 0L
        val fields = StructuralFields()
        fun borrowed(e: Expr) = StructuralFields.references(e) { x ->
            if (x is Expr.Entry && x.loc == location) setOf(key) else emptySet()
        }.isNotEmpty()
        fun reject(e: Expr) { if (borrowed(e)) fields.block(key) }
        fun load(e: Expr?) {
            if (e == null) return
            SsaBuilder.rewrite(e) { x ->
                if (x is Expr.Load && borrowed(x.address)) {
                    val offset = offset(x.address, location)
                    if (offset == null) fields.block(key)
                    else fields.read(key, offset, x.width, kinds(x))
                }
                null
            }
        }
        for (block in ssa.blocks.values) {
            block.phis.forEach { it.phiInputs?.values?.forEach(::load) }
            for (st in block.stmts) when (st) {
                is Stmt.Assign -> load(st.value.def)
                is Stmt.Store -> { reject(st.target); reject(st.value); load(st.target); load(st.value) }
                is Stmt.Call -> {
                    calls(st.site).forEach { reject(it); load(it) }
                    st.site.indirect?.let { reject(it); load(it) }
                }
                is Stmt.Return -> returns(st).forEach { reject(it); load(it) }
                is Stmt.Branch -> { reject(st.cond); load(st.cond) }
                is Stmt.Intrinsic -> st.args.forEach { reject(it); load(it) }
                else -> {}
            }
        }
        return fields.slots(listOf(key))
    }

    /** Only full-width copies of this entry plus constant displacement. */
    private fun offset(e: Expr, location: Loc): Long? {
        val roots = ExpressionRoots()
        val terms = arrayListOf<Expr>()
        fun flatten(e: Expr) {
            val x = roots.resolve(e)
            if (x is Expr.Binary && x.op == BinOp.ADD && x.width == 8) { flatten(x.a); flatten(x.b) }
            else terms.add(x)
        }
        flatten(e)
        val entry = Expr.Entry(location, 8)
        if (terms.count { it == entry } != 1 || terms.any { it != entry && it !is Expr.Const }) return null
        return terms.filterIsInstance<Expr.Const>().sumOf { it.value }
    }
}
