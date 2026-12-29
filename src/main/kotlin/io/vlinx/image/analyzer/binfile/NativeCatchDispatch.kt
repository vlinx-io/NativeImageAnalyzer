package io.vlinx.image.analyzer.binfile

import io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** A typed exception landing pad starts by comparing the caught RAX object's
 * hub. An exception-table target alone may instead be runtime cleanup code. */
internal object NativeCatchDispatch {
    fun isTyped(code: Map<Long, NativeValueFlow.Instruction>, entry: Long, resolveHub: (Long) -> String?): Boolean {
        var at = entry
        fun next(): NativeValueFlow.Instruction? {
            var i = code[at] ?: return null
            while (i.op == "nop") { at += i.size; i = code[at] ?: return null }
            at += i.size
            return i
        }
        val load = next() ?: return false
        if (load.op != "mov" || load.args.size != 2 || NativeScalarEntry.width(load.args[0]) != 4) return false
        val register = NativeValueFlow.register(load.args[0]) ?: return false
        val memory = NativeValueFlow.memory(load.args[1]) ?: return false
        if (memory.base != "rax" || memory.index != null || memory.offset != 0L || memory.bytes != 4) return false
        val shift = next() ?: return false
        if (shift.op != "shr" || shift.args.size != 2 || NativeValueFlow.register(shift.args[0]) != register ||
            NativeScalarEntry.width(shift.args[0]) != 4 || NativeValueFlow.number(shift.args[1]) != 5L) return false
        val compare = next() ?: return false
        if (compare.op != "cmp" || compare.args.size != 2 || NativeValueFlow.register(compare.args[0]) != register) return false
        val hub = NativeValueFlow.number(compare.args[1]) ?: return false
        if (resolveHub(hub).isNullOrBlank()) return false
        val branch = next() ?: return false
        return branch.op in setOf("je", "jz", "jne", "jnz") &&
            branch.args.firstOrNull()?.let(NativeValueFlow::number) in code
    }
}
