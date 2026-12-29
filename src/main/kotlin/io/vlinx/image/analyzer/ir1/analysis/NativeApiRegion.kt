package io.vlinx.image.analyzer.ir1.analysis

/** Validate an implementation region before lifting it to one public call.
 * Each normal path performs exactly one underlying invocation. */
internal object NativeApiRegion {
    fun prove(flow: NativeValueFlow, start: Long, end: Long, invocations: Set<Long>,
              objects: List<NativeValueFlow.Pointer>, helper: (Long) -> Boolean,
              implicitExit: (Long) -> Boolean): Boolean {
        val extents = objects.map { it to (NativeAllocationExtent.prove(flow, it) ?: return false) }
        val commits = extents.flatMap { it.second.commits }.toSet()
        val active = HashSet<Pair<Long, Int>>(); val proved = HashSet<Pair<Long, Int>>()
        var reachesEnd = false
        fun visit(at: Long, calls: Int): Boolean {
            if (at == end) { reachesEnd = true; return calls == 1 }
            if (implicitExit(at)) return true
            val key = at to calls
            if (key in proved) return true
            if (!active.add(key) || calls > 1) return false
            val i = flow.instructions[at] ?: return false
            if (!i.op.startsWith("j") && i.op !in setOf("mov", "movabs", "movsx", "movzx", "movsxd", "lea", "sub", "shl", "shr",
                    "and", "xor", "cmp", "test", "call", "nop", "prefetchnta")) return false
            if (i.op == "call" && at !in invocations && !helper(at)) return false
            val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if (memory != null && i.op !in setOf("cmp", "test", "nop", "prefetchnta") &&
                NativeValueFlow.stack(i.args.first()) == null && at !in commits) {
                val pointer = flow.pointer(at, NativeValueFlow.Location.Register(memory.base))
                if (memory.index != null || pointer == null || extents.none { (owner, size) ->
                        owner.encoding == pointer.encoding && owner.origins.containsAll(pointer.origins) &&
                            pointer.origins.isNotEmpty() && memory.offset >= 0 && memory.offset + memory.bytes <= size.bytes
                    }) return false
            }
            val next = flow.successors[at].orEmpty()
            if (next.isEmpty() || !next.all { visit(it, calls + if (at in invocations) 1 else 0) }) return false
            active.remove(key); proved.add(key); return true
        }
        return visit(start, 0) && reachesEnd
    }
}
