package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import java.util.WeakHashMap

/** Calendar's locale data is cached in an int array. Follow the provider result
 * into that fresh array and back into the receiver; never assume field offsets. */
internal object NativeCalendarLayout {
    private val cache = WeakHashMap<BinaryFile, Map<Long, String>>()
    fun getters(binary: BinaryFile): Map<Long, String> = synchronized(cache) { cache.getOrPut(binary) { discover(binary) } }
    private fun discover(binary: BinaryFile): Map<Long, String> {
        val mapping = binary.svmMapping()
        val setter = mapping.getMappedMethods().values.singleOrNull { it.className == "java.util.Calendar" && it.methodName == "setWeekCountData" } ?: return emptyMap()
        val native = NativeStaticInitialization.graph(binary, setter.address) ?: return emptyMap()
        val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls, preservedCalls = native.preservedCalls) ?: return emptyMap()
        val scalar = NativeScalarFlow(flow)
        val types = NativeAllocationTypes.forFlow(binary, flow)
        val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
        val contracts = mapOf("sun.util.locale.provider.CalendarDataUtility.retrieveFirstDayOfWeek" to "getFirstDayOfWeek",
            "sun.util.locale.provider.CalendarDataUtility.retrieveMinimalDaysInFirstWeek" to "getMinimalDaysInFirstWeek")
        val result = linkedMapOf<Long, String>()
        for ((provider, getter) in contracts) {
            val methods = io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods("java.util.Calendar")
            if (methods.none { it.name == getter && it.descriptor == "()I" && it.isPublic }) continue
            val calls = flow.instructions.values.filter { it.op == "call" && NativeValueFlow.number(it.args.first())?.let(mapping::getMethodName)?.substringBefore('(') == provider }
            if (calls.size != 1) continue
            val candidates = linkedSetOf<Long>()
            for (store in flow.instructions.values) {
                if (store.op != "mov") continue
                val memory = NativeValueFlow.memory(store.args.first()) ?: continue
                if (memory.index != null || memory.bytes != 4 || memory.offset < 8 || memory.offset % 4 != 0L) continue
                val value = scalar.value(store.address, store.args.last()) ?: continue
                if (value.offset != 0 || value.atom?.address != calls.single().address || value.atom.alternatives.isNotEmpty()) continue
                val location = NativeValueFlow.Location.Register(memory.base)
                val array = flow.pointer(store.address, location) ?: continue
                if (types.typeAt(store.address, location) != "[I") continue
                for (fieldStore in flow.instructions.values) {
                    if (fieldStore.op != "mov") continue
                    val field = NativeValueFlow.memory(fieldStore.args.first()) ?: continue
                    if (field.index != null || field.bytes != 4 || field.offset < 4 || flow.pointer(fieldStore.address,
                            NativeValueFlow.Location.Register(field.base)) != owner) continue
                    if (NativeFieldRead.scalar(flow, fieldStore.address, fieldStore.args.last(), array) == NativeFieldRead.Read(memory.offset, 4)) candidates.add(field.offset)
                }
            }
            val field = candidates.singleOrNull() ?: continue
            if (field in result) return emptyMap()
            result[field] = getter
        }
        return result
    }
}
