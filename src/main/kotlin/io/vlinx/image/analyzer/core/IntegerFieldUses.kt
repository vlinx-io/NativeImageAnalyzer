package io.vlinx.image.analyzer.core

/** Dword field reads demanded by an independently typed integer argument.
 * This proves a storage representation, not the source field declaration. */
internal object IntegerFieldUses {
    data class Read(val load: Expr.Load, val block: Long)

    fun reads(value: Expr, block: Long): Set<Read> {
        val pending = ArrayDeque(listOf(value to block))
        val seen = HashSet<SsaValue>()
        val result = linkedSetOf<Read>()
        var budget = 4096
        while (pending.isNotEmpty()) {
            if (--budget < 0) return emptySet()
            val (e, at) = pending.removeLast()
            when (e) {
                is Expr.Use -> if (seen.add(e.value)) {
                    val v = e.value
                    v.def?.let { pending.add(it to v.block) }
                    v.phiInputs?.forEach { (pred, input) -> pending.add(input to pred) }
                }
                is Expr.Ext -> if (e.width >= 4 && e.a.width >= 4) pending.add(e.a to at)
                is Expr.Trunc -> if (e.width >= 4) pending.add(e.a to at)
                // Do not walk pointer-width arithmetic or a load's address.
                is Expr.Binary -> if (e.width == 4) {
                    pending.add(e.a to at); pending.add(e.b to at)
                }
                is Expr.Unary -> if (e.width == 4 && e.a.width == 4) pending.add(e.a to at)
                is Expr.Select -> if (e.width >= 4) {
                    pending.add(e.yes to at); pending.add(e.no to at)
                }
                is Expr.Load -> if (e.width == 4) result.add(Read(e, at))
                // Calls, conversions, conditions and opaque expressions do not
                // transmit an integer requirement to their inputs.
                else -> Unit
            }
        }
        return result
    }

    fun fieldType(width: Int, stores: List<String>, loads: Set<String>, uses: Set<String>): String? {
        if (width != 4 || uses != setOf("int") || loads.isEmpty() ||
            loads.any { it != "plain" && it != "sext" } ||
            stores.any { it !in setOf("?", "const", "int") }) return null
        return "int"
    }
}
