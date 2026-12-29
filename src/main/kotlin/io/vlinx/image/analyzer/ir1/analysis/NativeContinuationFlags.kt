package io.vlinx.image.analyzer.ir1.analysis

/** A removed native region may change flags only if none are observed afterwards. */
internal object NativeContinuationFlags {
    fun unused(flow: NativeValueFlow, continuation: Long): Boolean {
        val completeWriters = setOf("cmp", "test", "add", "sub", "and", "or", "xor", "neg")
        val transparent = setOf("mov", "movabs", "movzx", "movsx", "movsxd", "lea", "nop", "push", "pop", "inc", "dec")
        val seen = hashSetOf<Long>()
        val todo = ArrayDeque<Long>(); todo.add(continuation)
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (!seen.add(at)) continue
            val insn = flow.instructions[at] ?: return false
            if (insn.op in completeWriters || insn.op == "ret") continue
            if (insn.op == "jmp") {
                if (NativeValueFlow.number(insn.args.first()) !in flow.instructions) return false
            } else if (insn.op !in transparent) return false
            val next = flow.successors[at].orEmpty()
            if (next.isEmpty()) return false
            todo.addAll(next)
        }
        return true
    }
}
