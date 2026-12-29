package io.vlinx.image.analyzer.core

/**
 * Verifies whether a pure SSA assignment containing memory loads between an
 * allocation and its ancestor constructor call can be safely evaluated strictly
 * before the allocation in emitted Java (without observable side effects).
 */
internal object PreSuperLoads {

    fun isHoistable(
        assign: Stmt.Assign,
        prior: List<InitializationWindow.Point>,
        allocation: CallSite,
        zeroStore: (Stmt.Store) -> Boolean
    ): Boolean {
        val def = assign.value.def ?: return false
        if (!ConstructorDelegation.observable(def)) return true
        // Every preceding statement in [allocation, assign) must be either a safe zero store on `allocation`
        // or an already-verified pure/hoistable assignment. No calls or non-allocation writes allowed.
        for (point in prior) {
            val st = point.statement
            if (st === assign) break
            when (st) {
                is Stmt.Store -> if (!zeroStore(st)) return false
                is Stmt.Assign -> Unit
                else -> return false
            }
        }
        val priorCalls = prior.takeWhile { it.statement !== assign }
            .mapNotNull { (it.statement as? Stmt.Call)?.site }
            .toSet()
        return isPurePreAllocTree(def, allocation, priorCalls, HashSet())
    }

    /** Returns `true` if [e] contains only pure ops + disjoint pre-alloc loads. */
    private fun isPurePreAllocTree(
        e: Expr,
        allocation: CallSite,
        priorCalls: Set<CallSite>,
        visited: MutableSet<SsaValue>
    ): Boolean = when (e) {
        is Expr.Const, is Expr.Entry -> true
        is Expr.Unary -> isPurePreAllocTree(e.a, allocation, priorCalls, visited)
        is Expr.Binary -> {
            if (e.op in setOf(BinOp.SDIV, BinOp.SREM, BinOp.UDIV, BinOp.UREM)) false
            else isPurePreAllocTree(e.a, allocation, priorCalls, visited) &&
                isPurePreAllocTree(e.b, allocation, priorCalls, visited)
        }
        is Expr.Trunc -> isPurePreAllocTree(e.a, allocation, priorCalls, visited)
        is Expr.Ext -> isPurePreAllocTree(e.a, allocation, priorCalls, visited)
        is Expr.Insert -> isPurePreAllocTree(e.a, allocation, priorCalls, visited) &&
            isPurePreAllocTree(e.b, allocation, priorCalls, visited)
        is Expr.Select -> isPurePreAllocTree(e.cond, allocation, priorCalls, visited) &&
            isPurePreAllocTree(e.yes, allocation, priorCalls, visited) &&
            isPurePreAllocTree(e.no, allocation, priorCalls, visited)
        is Expr.BoolToInt -> isPurePreAllocTree(e.cond, allocation, priorCalls, visited)
        is Expr.Flags -> isPurePreAllocTree(e.a, allocation, priorCalls, visited) &&
            isPurePreAllocTree(e.b, allocation, priorCalls, visited)
        is Expr.Cond -> isPurePreAllocTree(e.flags, allocation, priorCalls, visited)
        is Expr.Load -> isPurePreAllocTree(e.address, allocation, priorCalls, visited)
        is Expr.CallResult -> e.call !== allocation && e.call !in priorCalls
        is Expr.Use -> {
            val v = e.value
            if (!visited.add(v)) {
                true
            } else {
                val ok = v.def?.let { isPurePreAllocTree(it, allocation, priorCalls, visited) }
                    ?: run {
                        val ins = v.phiInputs?.values
                        !ins.isNullOrEmpty() && ins.all { isPurePreAllocTree(it, allocation, priorCalls, visited) }
                    }
                ok
            }
        }
        is Expr.Float, is Expr.Apply, is Expr.Read, is Expr.Caught, is Expr.Unknown -> false
    }
}
