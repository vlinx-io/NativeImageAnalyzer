package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** A native zero test selecting the two immutable Boolean string values. */
internal object NativeBooleanString {
    data class Selection(val input: String, val trueWhenNonzero: Boolean)

    fun select(flow: NativeValueFlow, before: Long, operand: String,
               stringAt: (Long) -> String?): Selection? {
        var at = before
        var location = NativeValueFlow.register(operand) ?: return null
        val seen = HashSet<Pair<Long, NativeValueFlow.Location.Register>>()
        while (seen.add(at to location)) {
            val definition = flow.reaching(at, location).singleOrNull()?.let { flow.instructions[it] } ?: return null
            if (definition.op == "mov" && definition.args.size == 2 && definition.args.all { NativeScalarEntry.width(it) == 8 }) {
                location = NativeValueFlow.register(definition.args[1]) ?: return null
                at = definition.address
                continue
            }
            if (definition.op !in setOf("cmove", "cmovz", "cmovne", "cmovnz") || definition.args.size != 2 ||
                definition.args.any { NativeScalarEntry.width(it) != 8 }) return null
            val condition = flow.predecessors[definition.address]?.singleOrNull()?.let { flow.instructions[it] } ?: return null
            if (condition.op != "test" || condition.args.size != 2 || condition.args[0] != condition.args[1]) return null
            val root = NativeScalarEntry.origin(flow, condition.address, condition.args[0], 4) ?: return null
            fun string(operand: String): String? {
                val reg = NativeValueFlow.register(operand) ?: return null
                val pointer = flow.pointer(definition.address, reg) ?: return null
                if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS) return null
                val objectOrigin = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: return null
                return stringAt(objectOrigin.offset)
            }
            val original = string(definition.args[0]) ?: return null
            val moved = string(definition.args[1]) ?: return null
            if (setOf(original, moved) != setOf("true", "false")) return null
            val zero = if (definition.op in setOf("cmove", "cmovz")) moved else original
            val input = when (root) {
                is NativeValueFlow.Location.Register -> root.name
                is NativeValueFlow.Location.Stack -> "dword ptr [rsp + ${root.offset}]"
            }
            return Selection(input, zero == "false")
        }
        return null
    }

    fun outputs(method: Method, flow: NativeValueFlow): Map<Long, Selection> {
        val mapping = method.binaryFile.svmMapping()
        return flow.instructions.values.filter { it.op == "call" }.mapNotNull { call ->
            val target = NativeValueFlow.number(call.args.first()) ?: return@mapNotNull null
            if (mapping.getMethodName(target)?.substringBefore('(') !in setOf("java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln")) return@mapNotNull null
            val selection = select(flow, call.address, "rsi") { offset ->
                (method.binaryFile.getInstanceFromHeap(offset)?.value as? StringInstanceInfo)?.value
            } ?: return@mapNotNull null
            call.address to selection
        }.toMap()
    }
}
