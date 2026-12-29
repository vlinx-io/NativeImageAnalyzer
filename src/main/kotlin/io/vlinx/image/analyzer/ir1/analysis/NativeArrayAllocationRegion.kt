package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

/** Candidate allocation regions; acceptance still requires all effects and fills. */
internal object NativeArrayAllocationRegion {
    data class Candidate(val start: Long, val end: Long, val header: Long, val length: String,
                         val descriptor: String, val result: String, val owner: NativeValueFlow.Pointer,
                         val members: Set<Long>, val fills: List<NativeArrayZeroing.Fill>)
    fun discover(method: Method): List<Candidate> {
        val flow = NativeStaticInitialization.graph(method) ?: return emptyList()
        val types = NativeAllocationTypes.forFlow(method.binaryFile, flow)
        fun name(at: Long) = flow.instructions[at]?.args?.firstOrNull()?.let(NativeValueFlow::number)
            ?.let { method.binaryFile.svmMapping().getMethodName(it)?.substringBefore('(') }
        val result = arrayListOf<Candidate>()
        for (header in flow.instructions.values) {
            if (header.op != "mov") continue
            val mem = NativeValueFlow.memory(header.args[0]) ?: continue
            if (mem.index != null || mem.offset != 4L || mem.bytes != 4) continue
            val fast = flow.pointer(header.address, NativeValueFlow.Location.Register(mem.base)) ?: continue
            if (fast.origins.isEmpty() || fast.origins.any { it !is NativeValueFlow.Origin.ThreadLocalLoad }) continue
            val input = NativeScalarEntry.register(flow, header.address, header.args[1], 4) ?: continue
            val type = types.typeAt(header.address, NativeValueFlow.Location.Register(mem.base)) ?: continue
            if (!type.startsWith("[")) continue
            val bytes = when (type) { "[J", "[D" -> 8; "[I", "[F" -> 4; "[S", "[C" -> 2; "[Z", "[B" -> 1; else -> if(type.startsWith("[L") || type.startsWith("[[")) 4 else continue }
            val fills = NativeArrayZeroing.prove(flow, fast, bytes) { at, op -> NativeScalarEntry.register(flow, at, op, 4) == input }
            val end = fills.filter { it.members.size > 1 }.singleOrNull()?.exit ?: continue
            val owner = flow.pointer(end, NativeValueFlow.Location.Register(mem.base)) ?: continue
            if (owner.origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().toSet() != fast.origins) continue
            val slow = owner.origins.filterIsInstance<NativeValueFlow.Origin.Call>()
            if (slow.size != 1 || owner.origins.size != fast.origins.size + 1 || types.typeAt(end, NativeValueFlow.Location.Register(mem.base)) != type) continue
            if (slow.any { !io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(name(it.address)) ||
                NativeScalarEntry.register(flow, it.address, "esi", 4) != input }) continue
            for (test in flow.instructions.values) {
                if (test.op != "test" || test.args.size != 2 || test.args[0] != test.args[1] || NativeScalarEntry.width(test.args[0]) != 4 ||
                    NativeScalarEntry.register(flow, test.address, test.args[0], 4) != input) continue
                val branch = flow.instructions[test.address + test.size] ?: continue
                if (branch.op != "jl") continue
                val bad = NativeValueFlow.number(branch.args[0]) ?: continue
                val badRegion = flow.region(setOf(bad), end)
                val calls = badRegion.filter { flow.instructions[it]?.op == "call" }
                if (calls.size != 1 || name(calls.single()) != "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNegativeArraySizeException") continue
                val throwing = calls.single()
                if (NativeScalarEntry.register(flow, throwing, "edi", 4) != input) continue
                val seenBad = hashSetOf<Long>()
                fun onlyThrow(at: Long): Boolean {
                    if (at == throwing) return at in flow.terminatingCalls
                    if (!seenBad.add(at)) return false
                    val i = flow.instructions[at] ?: return false
                    if (i.op !in setOf("mov", "nop", "lea")) return false
                    val next = flow.successors[at].orEmpty()
                    return next.size == 1 && onlyThrow(next.single())
                }
                if (!onlyThrow(bad)) continue
                val members = flow.region(setOf(test.address), end) - end
                if (header.address !in members || slow.any { it.address !in members } || fills.any { !members.containsAll(it.members) }) continue
                if (members.any { it != test.address && flow.predecessors[it].orEmpty().any { p -> p !in members } }) continue
                if (members.any { flow.exceptionTargets[it].orEmpty().isNotEmpty() }) continue
                result.add(Candidate(test.address, end, header.address, input, type, mem.base, owner, members, fills))
            }
        }
        return result
    }
}
