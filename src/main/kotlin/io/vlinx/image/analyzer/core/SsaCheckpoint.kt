package io.vlinx.image.analyzer.core

/** Failed region proofs must not leave split blocks, moved definitions or phi
 * edges behind. Call identity is preserved for already resolved API calls. */
internal class SsaCheckpoint(f: SsaFunction) {
    private val restoreActions = ArrayList<() -> Unit>()
    init {
        for (v in f.values) {
            val def = v.def; val inputs = v.phiInputs?.toMutableMap(); val block = v.block; val live = v.live
            restoreActions.add { v.def = def; v.phiInputs = inputs?.toMutableMap(); v.block = block; v.live = live }
        }
        for (b in f.blocks.values) {
            val stmts = b.stmts.toList(); val phis = b.phis.toList(); val pred = b.pred.toList(); val succ = b.succ.toList(); val idom = b.idom
            restoreActions.add {
                b.stmts.clear(); b.stmts.addAll(stmts); b.phis.clear(); b.phis.addAll(phis)
                b.pred.clear(); b.pred.addAll(pred); b.succ.clear(); b.succ.addAll(succ); b.idom = idom
            }
        }
        for (site in f.blocks.values.flatMap { it.stmts.filterIsInstance<Stmt.Call>() }.map { it.site }.distinct()) {
            val env = site.env.toMap(); val handlers = site.handlers.toSet(); val indirect = site.indirect
            restoreActions.add { site.env = env; site.handlers = handlers; site.indirect = indirect }
        }
    }
    fun restore() = restoreActions.forEach { it() }
}
