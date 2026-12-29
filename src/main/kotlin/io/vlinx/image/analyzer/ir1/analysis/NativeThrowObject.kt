package io.vlinx.image.analyzer.ir1.analysis

/** Fold only an immediate throw of the initialized receiver, never a later
 * throw reached through another observable operation or a conditional path. */
internal object NativeThrowObject {
    fun unwind(flow: NativeValueFlow, constructor: Long, isUnwind: (Long) -> Boolean): Long? {
        val call = flow.instructions[constructor]?.takeIf { it.op == "call" } ?: return null
        val receiver = flow.pointer(constructor, NativeValueFlow.Location.Register("rdi")) ?: return null
        var at = constructor + call.size
        while (true) {
            val i = flow.instructions[at] ?: return null
            if (i.op == "call") break
            if (i.op != "nop" && (i.op !in setOf("mov", "lea") ||
                    NativeValueFlow.register(i.args.firstOrNull().orEmpty()) == null)) return null
            at += i.size
        }
        return at.takeIf { isUnwind(it) && flow.pointer(it, NativeValueFlow.Location.Register("rdi")) == receiver }
    }
}
