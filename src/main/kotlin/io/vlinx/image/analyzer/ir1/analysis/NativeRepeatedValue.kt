package io.vlinx.image.analyzer.ir1.analysis

/** Two separate, acyclic calls to a pure unary reference operation. The caller
 * supplies its platform contract; native copies must prove the same receiver.
 * This delimits the new cross-dispatch lowering from legacy untyped regions. */
internal object NativeRepeatedValue {
    fun pair(flow: NativeValueFlow, calls: Set<Long>, receiver: String): Pair<Long, Long>? {
        val scalar = NativeScalarFlow(flow)
        for (first in calls) for (second in calls) {
            if (first == second) continue
            if (second !in flow.region(setOf(first), Long.MAX_VALUE)) continue
            if (first in flow.region(setOf(second), Long.MAX_VALUE)) continue
            val register = NativeValueFlow.register(receiver) ?: return null
            val a = flow.pointer(first, register)
            val b = flow.pointer(second, register)
            val same = if (a != null || b != null) a != null && a == b && a.encoding == NativeValueFlow.Encoding.ADDRESS
                else scalar.sameBits(first, receiver, second, receiver)
            if (same) return first to second
        }
        return null
    }
}
