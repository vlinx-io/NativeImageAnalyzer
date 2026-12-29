package io.vlinx.image.analyzer.ir1.analysis

/** Project a proved native region onto its observable operations. Only a unique
 * next operation is linearized. Divergence and invisible infinite loops reject. */
internal object NativeEffectOrder {
    data class Order<T>(val prefix: List<T>, val cycle: List<T>)
    fun <T> prove(entry: Long, edges: Map<Long, Set<Long>>, effects: Map<Long, T>,
                  transparent: (Long) -> Boolean): Order<T>? {
        val active = HashSet<Long>()
        val memo = HashMap<Long, Set<Long?>>()
        fun next(at: Long): Set<Long?>? {
            if (at in effects) return setOf(at)
            memo[at]?.let { return it }
            if (!transparent(at) || !active.add(at)) return null
            val targets = edges[at] ?: return null
            val result = linkedSetOf<Long?>()
            if (targets.isEmpty()) result.add(null)
            for (target in targets) result.addAll(next(target) ?: return null)
            active.remove(at); memo[at] = result
            return result
        }
        var at = next(entry)?.singleOrNull() ?: return null
        val order = arrayListOf<Long>()
        while (at !in order) {
            order.add(at)
            val successors = edges[at] ?: return null
            val choices = linkedSetOf<Long?>()
            if (successors.isEmpty()) choices.add(null)
            for (successor in successors) choices.addAll(next(successor) ?: return null)
            if (choices.size != 1) return null
            val target = choices.single() ?: return Order(order.map { effects.getValue(it) }, emptyList())
            at = target
        }
        val split = order.indexOf(at)
        return Order(order.take(split).map { effects.getValue(it) }, order.drop(split).map { effects.getValue(it) })
    }
}
