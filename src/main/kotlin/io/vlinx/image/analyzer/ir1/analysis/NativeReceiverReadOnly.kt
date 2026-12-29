package io.vlinx.image.analyzer.ir1.analysis

/** A fresh receiver cannot escape through a leaf field reader. The caller must
 * prove that these fields contain only values predating this allocation (no
 * self references). Copies of the receiver, including implicit ABI uses, fail. */
internal object NativeReceiverReadOnly {
    fun prove(flow: NativeValueFlow, fields: Set<Long>, safepoint: (Long) -> Boolean = { false }): Boolean {
        if (listOf("rsi", "rdx", "rcx", "r8", "r9").any { !NativeEntryUnused.prove(flow, it) }) return false
        for (i in flow.instructions.values) {
            val effect = InsnWriteEffects.of(i.mnemonic, i.operands, false) ?: return false
            val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if (memory != null && i.op !in setOf("cmp", "test", "nop", "prefetchnta") &&
                NativeValueFlow.stack(i.args.first()) == null) {
                // Only the runtime's thread-local safepoint counter is external
                // to the stack in this deliberately narrow reader proof.
                val next = flow.instructions[i.address + i.size]
                if (memory.base != "r15" || memory.index != null || memory.bytes != 4 ||
                    i.op != "sub" || NativeValueFlow.number(i.args.last()) != 1L || next?.op != "jle" ||
                    NativeValueFlow.number(next.args.first())?.let(safepoint) != true) return false
            }
            if (Long.MIN_VALUE !in flow.reaching(i.address, NativeValueFlow.Location.Register("rdi"))) continue
            if (i.op == "call") return false
            if ("rdi" in effect.reads) {
                val source = i.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return false
                if (i.op !in setOf("mov", "movsx", "movsxd", "movzx") || source.base != "rdi" ||
                    source.index != null || source.offset !in fields ||
                    i.args.firstOrNull()?.let(NativeValueFlow::register) == null) return false
            }
            if (i.args.firstOrNull()?.let(NativeValueFlow::register)?.name == "rdi" &&
                NativeScalarEntry.width(i.args.first()) !in setOf(4, 8)) return false
        }
        return true
    }
}
