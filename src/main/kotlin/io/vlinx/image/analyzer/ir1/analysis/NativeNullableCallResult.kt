package io.vlinx.image.analyzer.ir1.analysis

/** Call-result provenance through full-width copies and explicit null paths.
 * A null copy is accepted only on a zero test of that very same call result. */
internal object NativeNullableCallResult {
    fun calls(flow: NativeValueFlow, before: Long, operand: String): Set<NativeValueFlow.Origin.Call>? {
        val calls = linkedSetOf<NativeValueFlow.Origin.Call>(); val zeros = linkedSetOf<Long>()
        val seen = HashSet<Pair<Long, String>>()
        fun follow(at: Long, value: String): Boolean {
            if (!seen.add(at to value)) return true
            val location = NativeValueFlow.register(value) ?: NativeValueFlow.stack(value) ?: return false
            val definitions = flow.reaching(at, location)
            if (definitions.isEmpty()) return false
            for (definition in definitions) {
                val i = flow.instructions[definition] ?: return false
                if (i.op == "call" && location == NativeValueFlow.Location.Register("rax")) {
                    calls.add(NativeValueFlow.Origin.Call(i.address, NativeValueFlow.number(i.args.first())))
                } else if (i.op == "mov" && NativeScalarEntry.width(i.args.first()) == 8 && NativeScalarEntry.width(i.args.last()) == 8) {
                    if (i.args.last() == "r14") zeros.add(i.address)
                    else if (!follow(i.address, i.args.last())) return false
                } else return false
            }
            return true
        }
        if (!follow(before, operand) || calls.isEmpty()) return null
        for (zero in zeros) {
            val branch = flow.predecessors[zero]?.singleOrNull()?.let(flow.instructions::get) ?: return null
            if (branch.op !in setOf("je", "jz") || NativeValueFlow.number(branch.args.first()) != zero) return null
            val test = flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get) ?: return null
            if (test.op != "cmp" || test.args.size != 2 || test.args.last() != "r14") return null
            val register = NativeValueFlow.register(test.args.first()) ?: return null
            val pointer = flow.pointer(test.address, register) ?: return null
            if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS || pointer.origins.isEmpty() || pointer.origins.any { origin -> calls.none { it == origin } }) return null
        }
        return calls
    }
}
