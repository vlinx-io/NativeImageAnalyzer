package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal

/** Carry an already lifted scalar read through native copies. The producer must
 * execute at most once, so its static origin denotes one dynamic value. */
internal class NativeCapturedScalars(private val flow: NativeValueFlow, private val callInputs: (Long) -> Set<String>? = { null },
    private val unusedCallInput: (Long, String) -> Boolean = { _, _ -> false }) {
    private val scalars = NativeScalarFlow(flow)
    // A passed frame address permits a callee to mutate a saved scalar. The
    // register/slot graph alone cannot establish that alias contract.
    private val addressTakenFrame = flow.instructions.values.any { i ->
        val source = i.args.lastOrNull().orEmpty()
        val takesAddress = (i.op == "lea" && NativeValueFlow.memory(source)?.let { it.base == "rsp" || it.index == "rsp" } == true) ||
            (i.op == "mov" && NativeValueFlow.register(source)?.name == "rsp" && NativeValueFlow.register(i.args.first())?.name != "rsp")
        takesAddress && !onlyComparedBeforeOverwrite(i)
    }

    /** Stack-limit probes form a frame address without exposing it to a callee.
     * Follow every CFG path and full-width register copy; any other use fails closed. */
    private fun onlyComparedBeforeOverwrite(origin: NativeValueFlow.Instruction): Boolean {
        val target = NativeValueFlow.register(origin.args.first())?.name ?: return false
        val todo = ArrayDeque<Pair<Long, String>>()
        flow.successors[origin.address].orEmpty().forEach { todo.add(it to target) }
        val seen = hashSetOf<Pair<Long, String>>()
        while (todo.isNotEmpty()) {
            val state = todo.removeLast()
            if (!seen.add(state)) continue
            val (address, register) = state
            val insn = flow.instructions.getValue(address)
            if (insn.op == "call") {
                val target = NativeValueFlow.number(insn.args.first()) ?: return false
                val inputs = callInputs(target)
                if ((inputs == null || register in inputs) && !unusedCallInput(target, register)) return false
                // An unused input need not be overwritten by the callee. Retain
                // the possible address until an explicit caller overwrite.
                flow.successors[address].orEmpty().forEach { todo.add(it to register) }
                continue
            }
            if (insn.op in setOf("ret", "retf")) return false
            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return false
            var copied: String? = null
            if (register in effects.reads) {
                val pointerUse = insn.args.any { arg -> NativeValueFlow.memory(arg)?.let { it.base == register || it.index == register } == true }
                if (pointerUse) return false
                if (insn.op == "mov" && insn.args.size == 2 && insn.args[1] == register) {
                    copied = NativeValueFlow.register(insn.args[0])?.name ?: return false
                    if (insn.args[0] != copied) return false
                } else if (insn.op !in setOf("cmp", "test")) return false
            }
            for (next in flow.successors[address].orEmpty()) {
                if (register !in effects.writes) todo.add(next to register)
                copied?.takeUnless { it == "rsp" }?.let { todo.add(next to it) }
            }
        }
        return true
    }
    private val captured = linkedMapOf<NativeScalarFlow.Value, NativeScalarLocal>()
    fun capture(at: Long, operand: String): NativeScalarLocal? {
        if (addressTakenFrame || NativeScalarEntry.width(operand) != 4) return null
        val insn = flow.instructions[at] ?: return null
        val todo = ArrayDeque<Long>(); todo.addAll(flow.successors[at].orEmpty())
        val seen = hashSetOf<Long>()
        while (todo.isNotEmpty()) {
            val next = todo.removeLast()
            if (next == at) return null
            if (seen.add(next)) todo.addAll(flow.successors[next].orEmpty())
        }
        val value = scalars.value(at + insn.size, operand) ?: return null
        val atom = value.atom ?: return null
        if (atom.address != at || atom.alternatives.isNotEmpty() || value.offset != 0) return null
        return captured.getOrPut(value) { NativeScalarLocal("nativeRead${at.toString(16)}", "int") }
    }
    fun value(at: Long, operand: String): NativeScalarLocal? {
        if (captured.isEmpty() || NativeScalarEntry.width(operand) != 4) return null
        return scalars.value(at, operand)?.let(captured::get)
    }
}
