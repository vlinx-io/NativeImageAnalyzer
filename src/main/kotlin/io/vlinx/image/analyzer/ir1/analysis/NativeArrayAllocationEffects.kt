package io.vlinx.image.analyzer.ir1.analysis

/** All paths must allocate exactly once and zero that allocation before escape. */
internal object NativeArrayAllocationEffects {
    fun prove(flow: NativeValueFlow, candidate: NativeArrayAllocationRegion.Candidate): Boolean {
        val c = candidate
        val bytes = when(c.descriptor) { "[J", "[D" -> 8; "[S", "[C" -> 2; "[Z", "[B" -> 1; else -> 4 }
        val commits = NativeDynamicArrayExtent.commits(flow, c.owner, bytes) { at, operand ->
            NativeScalarEntry.register(flow, at, operand, 4) == c.length
        } ?: return false
        if (!c.members.containsAll(commits)) return false
        val slow = c.owner.origins.filterIsInstance<NativeValueFlow.Origin.Call>().singleOrNull()?.address ?: return false
        val fast = c.owner.copy(origins = c.owner.origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().toSet())
        val frame = NativeStackFrame(flow)
        val floor = frame.address(c.start, "qword ptr [rsp]") ?: return false
        fun local(at: Long, operand: String): Boolean {
            val m = NativeValueFlow.memory(operand) ?: return false
            if (m.base != "rsp" || m.index != null || m.bytes !in setOf(4,8)) return false
            val offset = frame.address(at, operand) ?: return false
            return offset >= floor && offset + m.bytes <= 0
        }
        val fills = c.fills.associateBy { it.entry }
        val fillMembers = c.fills.flatMap { it.members }.toSet()
        val pure = setOf("mov", "lea", "add", "sub", "and", "shl", "xor", "cmp", "test", "nop", "jmp", "jl", "ja", "jae")
        for (at in c.members) {
            val i = flow.instructions.getValue(at)
            if (i.op == "call") {
                if (at != slow && at !in flow.terminatingCalls) return false
                continue
            }
            if (at in fillMembers || i.op == "nop" || i.op.startsWith("prefetch")) continue
            if (i.op !in pure) return false
            for ((index, operand) in i.args.withIndex()) {
                val memory = NativeValueFlow.memory(operand)
                if (memory == null) {
                    if ('[' in operand && (i.op != "lea" || Regex("\\b(?:rsp|esp)\\b").containsMatchIn(operand))) return false
                    continue
                }
                if (i.op == "lea") {
                    // Frame addresses must not escape into the allocation API.
                    if (memory.base == "rsp" || memory.index == "rsp") return false
                    continue
                }
                val write = index == 0 && i.op == "mov"
                if (memory.base == "rsp") { if (!local(at, operand)) return false; continue }
                if (memory.base == "r15" && memory.index == null && memory.bytes == 8) {
                    if (write && at !in commits) return false
                    continue
                }
                if (!write || memory.index != null || memory.bytes != 4 || memory.offset !in setOf(0L,4L) ||
                    flow.pointer(at, NativeValueFlow.Location.Register(memory.base)) != fast) return false
                if (memory.offset == 4L && at != c.header) return false
            }
        }
        val branch = flow.instructions[c.start]?.let { flow.instructions[it.address + it.size] } ?: return false
        if (branch.op != "jl") return false
        data class State(val at: Long, val allocated: Boolean, val zeroed: Boolean)
        val active = hashSetOf<State>(); val done = hashSetOf<State>()
        fun visit(state: State): Boolean {
            if (state.at == c.end) return state.allocated && state.zeroed
            if (state.at !in c.members || !active.add(state)) return false
            if (state in done) { active.remove(state); return true }
            var allocated = state.allocated; var zeroed = state.zeroed
            if (state.at in commits || state.at == slow) {
                if (allocated) return false
                allocated = true; zeroed = state.at == slow
            }
            val fill = fills[state.at]
            if (fill != null) {
                if (!allocated || zeroed) return false
                zeroed = true
            }
            val targets = if (fill != null) setOf(fill.exit) else flow.successors[state.at].orEmpty()
            if (targets.isEmpty() || targets.any { !visit(State(it, allocated, zeroed)) }) return false
            active.remove(state); done.add(state); return true
        }
        return visit(State(branch.address + branch.size, false, false))
    }
}
