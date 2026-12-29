package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Reference fields initialized from factory inputs in a fresh, non-escaping
 * object. No Java constructor parameter ordering is assumed here. */
internal object NativeConstructedFields {
    data class Summary(val type: String, val referenceArguments: Map<Long, String>, val fields: Set<Long>)
    fun at(binary: BinaryFile, factory: Long): Summary? {
        val native = NativeStaticInitialization.graph(binary, factory) ?: return null
        val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
            preservedCalls = native.preservedCalls) ?: return null
        val type = NativeAllocationTypes.forFlow(binary, flow).returnedType()?.takeIf { !it.startsWith('[') } ?: return null
        val ret = flow.instructions.values.filter { it.op == "ret" }.singleOrNull() ?: return null
        val owner = flow.pointer(ret.address, NativeValueFlow.Location.Register("rax")) ?: return null
        fun name(target: Long) = binary.svmMapping().getMethodName(target)?.substringBefore('(')
        val privateRegion = NativePrivateConstruction.prove(flow, flow.instructions.keys.minOrNull()!!, ret.address, listOf(owner), { at ->
            io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(
                NativeValueFlow.number(flow.instructions.getValue(at).args.first())?.let(::name)
            )
        }, { at ->
            val i = flow.instructions.getValue(at)
            val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
            val branch = flow.instructions[i.address + i.size]
            i.op == "sub" && memory?.base == "r15" && memory.index == null && memory.bytes == 4 &&
                NativeValueFlow.number(i.args.last()) == 1L && branch?.op == "jle" &&
                NativeValueFlow.number(branch.args.first())?.let(::name)?.let(NativeTailSafepoint::isPreservingStub) == true
        }, { NativeAllocationTypes.runtimeExit(name(it)) != null })
        if (!privateRegion) return null
        val births = owner.origins.map { when (it) {
            is NativeValueFlow.Origin.Call -> it.address
            is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
            else -> return null
        } }.toSet()
        val fields = flow.instructions.values.mapNotNull { i ->
            if (i.op != "mov") return@mapNotNull null
            val memory = NativeValueFlow.memory(i.args.first()) ?: return@mapNotNull null
            val base = flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base))
            // This only collects candidate slots. A subset of allocation origins
            // is not proof that the store reaches the returned object; the
            // path-correlated query below must prove every incoming path.
            if (memory.index != null || memory.offset < 4 || base?.encoding != NativeValueFlow.Encoding.ADDRESS ||
                base.origins.isEmpty() || !owner.origins.containsAll(base.origins)) return@mapNotNull null
            memory.offset to memory.bytes
        }.distinct()
        val references = linkedMapOf<Long, String>()
        for ((offset, bytes) in fields) {
            val stores = flow.fieldWritesAt(ret.address, NativeValueFlow.Location.Register("rax"), offset, bytes, births)
            if (stores.missing.isNotEmpty() || stores.sites.isEmpty()) return null
            val arguments = linkedSetOf<String>()
            for (at in stores.sites) {
                val i = flow.instructions.getValue(at)
                if (NativeValueFlow.number(i.args.last()) == 0L) continue
                val register = NativeValueFlow.register(i.args.last()) ?: return null
                val pointer = flow.pointer(at, register)
                if (bytes == 4 && pointer?.encoding == NativeValueFlow.Encoding.COMPRESSED_REFERENCE) {
                    val input = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Argument ?: return null
                    arguments.add(input.register)
                } else if (NativeScalarEntry.register(flow, at, i.args.last(), bytes) == null) return null
            }
            if (arguments.isNotEmpty()) references[offset] = arguments.singleOrNull() ?: return null
        }
        return Summary(type, references, fields.map { it.first }.toSet())
    }
}
