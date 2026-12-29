package io.vlinx.image.analyzer.ir1.analysis

/** ExceptionUnwind enters a decoded handler with the caught reference in RAX.
 * Do not infer that value from the interrupted call's ordinary return ABI. */
internal object NativeCaughtValue {
    fun flow(native: NativeValueFlow, entry: Long): NativeValueFlow? {
        // Normal reachability may omit isolated handler bodies. Traverse the
        // native successors from a graph rooted at the handler instead.
        val instructions = native.instructions.values.filter { it.address >= entry }
        val graph = NativeValueFlow.create(instructions, entryArguments = true,
            terminatingCalls = native.terminatingCalls.filter { it >= entry }.toSet(),
            preservedCalls = native.preservedCalls.filterKeys { it >= entry }, entryPointerRegisters = setOf("rax")) ?: return null
        if (graph.instructions.keys.minOrNull() != entry) return null
        // A backward edge outside this slice would need the omitted definitions.
        val reachable = graph.region(setOf(entry), Long.MAX_VALUE)
        if (graph.instructions.values.any { it.op.startsWith("j") && NativeValueFlow.number(it.args[0])?.let { target ->
                target in native.instructions && target < entry && it.address in reachable
            } == true }) return null
        return graph
    }
    fun isCaught(flow: NativeValueFlow, before: Long, operand: String): Boolean {
        val location = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return false
        return flow.pointer(before, location) == NativeValueFlow.Pointer(
            setOf(NativeValueFlow.Origin.Argument("rax")), NativeValueFlow.Encoding.ADDRESS)
    }
}
