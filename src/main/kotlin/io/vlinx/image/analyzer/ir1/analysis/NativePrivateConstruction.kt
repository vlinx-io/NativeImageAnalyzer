package io.vlinx.image.analyzer.ir1.analysis

/** Check a construction region before replacing it by a proved bootstrap API.
 * Writes must stay in fresh allocations, their TLAB reservation, stack, or
 * proved GC card metadata. An unrelated heap write is never transparent. */
internal object NativePrivateConstruction {
    fun prove(flow: NativeValueFlow, start: Long, end: Long,
              objects: List<NativeValueFlow.Pointer>, allowedCall: (Long) -> Boolean,
              extraWrite: (Long) -> Boolean = { false }, externalExit: (Long) -> Boolean = { false }): Boolean {
        val extents = objects.map { it to (NativeAllocationExtent.prove(flow, it) ?: return false) }
        val commits = extents.flatMap { it.second.commits }.toSet()
        val gc = NativeGcMetadata(flow)
        val seen = HashSet<Long>()
        val todo = ArrayDeque<Long>(); todo.add(start)
        var reachedEnd = false
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (!seen.add(at)) continue
            if (at == end) { reachedEnd = true; continue }
            val i = flow.instructions[at] ?: return false
            if (!i.op.startsWith("j") && i.op !in setOf("mov", "movabs", "lea", "add", "sub", "shl", "shr", "sar",
                    "and", "or", "xor", "cmp", "test", "call", "nop", "prefetchnta", "lock add")) return false
            if (i.op == "call" && !allowedCall(at)) return false
            val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
            val writes = memory != null && i.op !in setOf("cmp", "test", "nop", "prefetchnta")
            if (writes && NativeValueFlow.stack(i.args.first()) == null && at !in commits && !extraWrite(at)) {
                val base = flow.pointer(at, NativeValueFlow.Location.Register(memory!!.base))
                val own = memory.index == null && base?.encoding == NativeValueFlow.Encoding.ADDRESS &&
                    base.origins.isNotEmpty() && extents.any { (pointer, size) ->
                        pointer.origins.containsAll(base.origins) && memory.offset >= 0 &&
                            memory.offset + memory.bytes <= size.bytes
                    }
                // Each owner has a proved fresh TLAB path and the caller proves
                // the same non-array class on the slow allocation path.
                if (!own && extents.none { (pointer, size) -> gc.isCardWrite(at, pointer, size.bytes, knownAligned = true) }) return false
            }
            val next = flow.successors[at].orEmpty() - flow.exceptionTargets[at].orEmpty()
            if (next.isEmpty()) return false
            if (i.op.startsWith("j") && NativeValueFlow.number(i.args.first()) !in flow.instructions &&
                NativeValueFlow.number(i.args.first())?.let(externalExit) != true) return false
            todo.addAll(next)
        }
        // A hidden cycle would prevent the public constructor from necessarily
        // being reached. Check the normal operation projection as well.
        val edges = seen.associateWith { at -> if (at == end) emptySet() else
            flow.successors[at].orEmpty() - flow.exceptionTargets[at].orEmpty() }
        return reachedEnd && NativeEffectOrder.prove(start, edges, mapOf(end to end)) { it in seen } != null
    }
}
