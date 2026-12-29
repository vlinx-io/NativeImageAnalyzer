package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** A single boolean receiver field, identified through a mapped setter's
 * actual store and its masked ABI input. */
internal object NativeBooleanSetter {
    fun field(binary: BinaryFile, owner: String, name: String): Long? {
        val methods = binary.svmMapping().getMappedMethods().values.filter { it.className == owner && it.methodName == name }
        if (methods.isEmpty()) return null
        return methods.map { method ->
            val graph = NativeStaticInitialization.graph(binary, method.address) ?: return null
            val flow = NativeValueFlow.create(graph.instructions.values.toList(), entryArguments = true,
                exceptionTargets = graph.exceptionTargets, terminatingCalls = graph.terminatingCalls,
                preservedCalls = graph.preservedCalls) ?: return null
            val receiver = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
            val writes = flow.instructions.values.filter { i -> i.op == "mov" && i.args.firstOrNull()?.let(NativeValueFlow::memory)?.let {
                flow.pointer(i.address, NativeValueFlow.Location.Register(it.base)) == receiver
            } == true }
            if (writes.isEmpty()) return null
            writes.map { store ->
                val slot = NativeValueFlow.memory(store.args.first()) ?: return null
                if (slot.bytes != 1 || slot.index != null || slot.offset < 0) return null
                val source = NativeValueFlow.register(store.args.last()) ?: return null
                val mask = flow.reaching(store.address, source).singleOrNull()?.let(flow.instructions::get) ?: return null
                if (mask.op != "and" || NativeScalarEntry.width(mask.args.first()) != 4) return null
                val literal = NativeValueFlow.number(mask.args.last()) ?: NativeValueFlow.memory(mask.args.last())?.let {
                    if (it.base != "rip" || it.index != null || it.bytes != 4) return null
                    java.nio.ByteBuffer.wrap(binary.readMemory(mask.address + mask.size + it.offset, 4))
                        .order(java.nio.ByteOrder.LITTLE_ENDIAN).int.toLong()
                }
                if (literal != 1L || NativeScalarEntry.register(flow, mask.address, mask.args.first(), 4) != "rsi") return null
                slot.offset
            }.distinct().singleOrNull() ?: return null
        }.distinct().singleOrNull()
    }
}
