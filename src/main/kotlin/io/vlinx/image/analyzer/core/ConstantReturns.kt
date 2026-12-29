package io.vlinx.image.analyzer.core

/** Prove a closed return graph consists solely of constants and forwarded results.
 * A cycle is not evidence by itself, and zero alone may still be a null reference.
 */
internal object ConstantReturns {
    fun type(target: Long, returns: (Long) -> List<Expr>?): String? {
        val methods = HashSet<Long>()
        val values = HashSet<SsaValue>()
        val constants = HashSet<Long>()
        val todo = ArrayDeque<Expr>()
        fun method(address: Long): Boolean {
            if (!methods.add(address)) return true
            if (methods.size > 64) return false
            val result = returns(address)?.takeIf { it.isNotEmpty() } ?: return false
            todo.addAll(result)
            return true
        }
        if (!method(target)) return null
        var steps = 0
        while (todo.isNotEmpty()) {
            if (++steps > 10000) return null
            when (val e = todo.removeLast()) {
                is Expr.Const -> constants.add(e.value)
                is Expr.Use -> if (values.add(e.value)) {
                    val v = e.value
                    if (v.def != null) todo.add(v.def!!)
                    else todo.addAll(v.phiInputs?.values?.takeIf { it.isNotEmpty() } ?: return null)
                }
                is Expr.Select -> { todo.add(e.yes); todo.add(e.no) }
                is Expr.CallResult -> {
                    if (!TargetAbi.isIntReturn(e.loc) || !method(e.call.target ?: return null)) return null
                }
                else -> return null
            }
        }
        if (constants.none { it != 0L }) return null
        return if (constants.all { it in Int.MIN_VALUE..Int.MAX_VALUE }) "int" else "long"
    }
}
