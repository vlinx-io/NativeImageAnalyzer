package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Queue storage is learned from the runtime's atomic signal operation. It is
 * not a license to erase a queue walk: callers still prove its control flow. */
internal data class MonitorQueueLayout(val next: Long, val status: Long) {
    companion object {
        fun fromSignal(flow: NativeValueFlow, function: SsaFunction, abi: TargetAbi = function.abi): MonitorQueueLayout? {
            val arg0 = abi.intArg(0)
            val proof = MonitorLayout.Proof(arg0)
            return function.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Store>().mapNotNull { store ->
                val op = flow.instructions[store.address]?.op
                if (store.width != 4 || (op != "lock cmpxchg" && op?.startsWith("cas") != true)) return@mapNotNull null
                val choice = proof.root(store.value) as? Expr.Select ?: return@mapNotNull null
                val cond = proof.root(choice.cond) as? Expr.Cond ?: return@mapNotNull null
                val flags = proof.root(cond.flags) as? Expr.Flags ?: return@mapNotNull null
                if (cond.cc != Cc.E || flags.kind != FlagKind.CMP || flags.operandWidth != 4) return@mapNotNull null
                val current = proof.low(flags.b, 4) as? Expr.Load ?: return@mapNotNull null
                val unchanged = proof.low(choice.no, 4) as? Expr.Load ?: return@mapNotNull null
                if (current.width != 4 || unchanged.width != 4 ||
                    proof.address(current.address) != proof.address(store.target) ||
                    proof.address(unchanged.address) != proof.address(store.target)) return@mapNotNull null
                val mask = proof.low(choice.yes, 4) as? Expr.Binary ?: return@mapNotNull null
                if (mask.op != BinOp.AND || mask.width != 4 || (proof.low(mask.b, 4) as? Expr.Const)?.value?.toInt() != -2)
                    return@mapNotNull null
                val expected = proof.low(flags.a, 4) as? Expr.Load ?: return@mapNotNull null
                if (proof.low(mask.a, 4) != expected || expected.width != 4 ||
                    proof.address(expected.address) != proof.address(store.target)) return@mapNotNull null
                val (node, status) = proof.address(store.target) ?: return@mapNotNull null
                val (head, next) = proof.decodedSlot(node)?.let(proof::address) ?: return@mapNotNull null
                if (head != Expr.Entry(arg0, 8) || next < 4 || status < 4 || next % 4 != 0L || status % 4 != 0L || next == status)
                    return@mapNotNull null
                MonitorQueueLayout(next, status)
            }.distinct().singleOrNull()
        }
    }
}
