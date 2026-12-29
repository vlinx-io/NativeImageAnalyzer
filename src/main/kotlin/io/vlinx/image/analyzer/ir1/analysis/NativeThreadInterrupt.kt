package io.vlinx.image.analyzer.ir1.analysis

/** Native tail of PlatformThreads.sleep0's getAndClearInterrupt. The caller
 * proves the platform inline frames and the exceptional destinations. No TLS
 * or Thread field offset is assumed. */
internal object NativeThreadInterrupt {
    data class Tail(val normal: Long, val interrupted: Long, val nullThread: Long, val field: NativeValueFlow.Memory,
                    val normalBranches: Map<Long, Boolean>)
    fun tail(flow: NativeValueFlow, afterSleep: Long): Tail? {
        var at = afterSleep
        var thread: String? = null
        var decoded: String? = null
        var nullThread: Long? = null
        var tested = false
        val normalBranches = linkedMapOf<Long, Boolean>()
        val seen = HashSet<Long>()
        while (seen.add(at)) {
            val i = flow.instructions[at] ?: return null
            val next = at + i.size
            if (i.op == "nop") { at = next; continue }
            if (i.args.isEmpty()) return null
            val destination = NativeValueFlow.register(i.args[0])
            val source = i.args.getOrNull(1)?.let(NativeValueFlow::memory)
            when {
                i.op == "mov" && destination != null && source?.base == "r15" && source.index == null &&
                    source.bytes == 4 && NativeScalarEntry.width(i.args[0]) == 4 && thread == null -> thread = destination.name
                i.op == "lea" && destination != null && source?.base == "r14" && source.index == thread && source.scale == 8 &&
                    source.offset == 0L && NativeScalarEntry.width(i.args[0]) == 8 -> decoded = destination.name
                i.op == "test" && thread != null && i.args.size == 2 && i.args[0] == i.args[1] &&
                    NativeValueFlow.register(i.args[0])?.name == thread -> tested = true
                i.op in setOf("je", "jz") && tested && nullThread == null -> {
                    nullThread = NativeValueFlow.number(i.args[0]) ?: return null; tested = false
                    normalBranches[at] = false
                }
                i.op == "cmp" && nullThread != null && NativeValueFlow.number(i.args.last()) == 0L -> {
                    val field = NativeValueFlow.memory(i.args[0]) ?: return null
                    if (field.bytes != 1 || !((field.base == "r14" && field.index == thread && field.scale == 8) ||
                                (field.base == decoded && field.index == null))) return null
                    val branch = flow.instructions[next] ?: return null
                    val target = branch.args.firstOrNull()?.let(NativeValueFlow::number) ?: return null
                    val equal = when(branch.op) { "je", "jz" -> true; "jne", "jnz" -> false; else -> return null }
                    val normal = if (equal) target else next + branch.size
                    val interrupted = if (equal) next + branch.size else target
                    var clear = flow.instructions[interrupted] ?: return null
                    while (clear.op == "nop") clear = flow.instructions[clear.address + clear.size] ?: return null
                    if (clear.op != "mov" || NativeValueFlow.memory(clear.args[0]) != field || NativeValueFlow.number(clear.args.last()) != 0L) return null
                    normalBranches[branch.address] = equal
                    return Tail(normal, interrupted, nullThread, field, normalBranches)
                }
                else -> return null
            }
            at = next
        }
        return null
    }
}
