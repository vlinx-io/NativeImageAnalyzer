package io.vlinx.image.analyzer.core

/** A native block may contain an out-of-method runtime exit before its real terminator. */
internal object RuntimeBranches {
    /** A decoded entry reference compared with the native null sentinel. Keeping
     * its explicit NPE edge preserves failure order even if later field reads
     * are conditional or the inlined receiver's body never dereferences it. */
    fun entryNullSuccessor(branch: Stmt.Branch): Long? {
        val roots = ExpressionRoots()
        val condition = roots.resolve(branch.cond) as? Expr.Cond ?: return null
        if (condition.cc !in setOf(Cc.E, Cc.NE)) return null
        val flags = roots.resolve(condition.flags) as? Expr.Flags ?: return null
        if (flags.kind != FlagKind.CMP || flags.operandWidth != 8) return null
        val a = roots.resolve(flags.a); val b = roots.resolve(flags.b)
        val entry = (if (TargetAbi.isHeapBaseEntry(a)) b else if (TargetAbi.isHeapBaseEntry(b)) a else null) as? Expr.Entry ?: return null
        val regName = (entry.loc as? Loc.Reg)?.name
        val isEntryParam = regName in TargetAbi.LINUX_AMD64.intParamSet || regName in TargetAbi.DARWIN_AARCH64.intParamSet
        if (entry.width != 8 || !isEntryParam) return null
        return if (condition.cc == Cc.E) branch.taken else branch.fallthrough
    }

    fun stripEmbedded(ssa: SsaFunction, self: Long?, methodAt: (Long) -> Long?) {
        for (block in ssa.blocks.values) {
            val last = block.stmts.lastOrNull()
            block.stmts.removeAll { st ->
                if (st !is Stmt.Branch || st === last || st.fallthrough !in block.instructions) false
                else {
                    val owner = methodAt(st.taken)
                    if (st.taken in ssa.blocks || self == null || owner == null || owner == self)
                        throw CorePipeline.Unsupported("unproven embedded branch at 0x${st.address.toString(16)}")
                    true
                }
            }
        }
    }
}
