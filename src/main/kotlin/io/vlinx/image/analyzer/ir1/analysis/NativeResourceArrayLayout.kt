package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformArrayGetter
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Associate public defensive getters with actual native field stores through
 * the bootstrap resource-key/conversion contract. Offset ambiguity is unknown. */
internal object NativeResourceArrayLayout {
    fun getters(binary: BinaryFile, owner: String): Map<Long, String> {
        val contracts = PlatformArrayGetter.contracts(owner)
        val mapping = binary.svmMapping()
        val evidence = linkedMapOf<Long, MutableSet<String>>()
        for (initializer in contracts.map { it.initializer }.distinct()) {
            val methods = mapping.getMappedMethods().values.filter { it.className == owner && it.methodName == initializer }
            for (method in methods) {
                val graph = NativeStaticInitialization.graph(binary, method.address) ?: continue
                val flow = NativeValueFlow.create(graph.instructions.values.toList(), entryArguments = true,
                    exceptionTargets = graph.exceptionTargets, terminatingCalls = graph.terminatingCalls,
                    preservedCalls = graph.preservedCalls) ?: continue
                val types = NativeAllocationTypes.forFlow(binary, flow)
                for (call in flow.instructions.values) {
                    if (call.op != "call") continue
                    val target = NativeValueFlow.number(call.args.first()) ?: continue
                    val name = mapping.getMethodName(target)?.substringBefore('(') ?: continue
                    val candidates = contracts.filter { it.initializer == initializer && it.converter.owner + "." + it.converter.name == name }
                    if (candidates.isEmpty()) continue
                    val input = NativeNullableCallResult.calls(flow, call.address, "rdi") ?: continue
                    val keys = input.mapNotNull { origin ->
                        val provider = origin as? NativeValueFlow.Origin.Call ?: return@mapNotNull null
                        if (provider.target?.let(mapping::getMethodName)?.substringBefore('(') != "java.util.ResourceBundle.getObject") return@mapNotNull null
                        val key = flow.pointer(provider.address, NativeValueFlow.Location.Register("rsi"))?.origins?.singleOrNull()
                            as? NativeValueFlow.Origin.ImageObject ?: return@mapNotNull null
                        (binary.getInstanceFromHeap(key.offset)?.value as? StringInstanceInfo)?.value
                    }
                    if (keys.size != input.size) continue
                    val contract = candidates.singleOrNull { keys.distinct() == listOf(it.resourceKey) } ?: continue
                    val value = setOf(NativeValueFlow.Origin.Call(call.address, target))
                    for (store in flow.instructions.values) {
                        if (store.op != "mov") continue
                        val field = NativeValueFlow.memory(store.args.first()) ?: continue
                        if (field.bytes != 4 || field.index != null || field.offset < 4) continue
                        if (types.typeAt(store.address, NativeValueFlow.Location.Register(field.base)) != owner) continue
                        val source = NativeValueFlow.register(store.args.last()) ?: continue
                        val pointer = flow.pointer(store.address, source) ?: continue
                        if (pointer.encoding != NativeValueFlow.Encoding.COMPRESSED_REFERENCE || pointer.origins != value) continue
                        evidence.getOrPut(field.offset) { linkedSetOf() }.add(contract.getter)
                    }
                }
            }
        }
        return evidence.mapNotNull { (offset, names) -> names.singleOrNull()?.let { offset to it } }.toMap()
    }
}
