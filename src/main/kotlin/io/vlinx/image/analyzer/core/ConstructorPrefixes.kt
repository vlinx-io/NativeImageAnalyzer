package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.*

/** Initialization bytes of a fresh receiver before one platform constructor call.
 * A template is published only by an independently recovered constructor factory.
 * Unknown inputs, overlapping writes and incomplete paths are not templates.
 */
internal object ConstructorPrefixes {
    data class Write(val offset: Long, val width: Int, val constant: Long?, val self: Boolean)
    data class Prefix(val target: Long, val writes: Map<Long, Write>) {
        fun sameState(other: Prefix): Boolean = target == other.target &&
            writes.values.toSet() == other.writes.values.toSet()
    }
    data class Template(val parent: String, val prefix: Prefix)

    private val cache = java.util.WeakHashMap<BinaryFile, HashMap<Triple<Long, Long, String>, Prefix?>>()
    fun at(binary: BinaryFile, method: Long, call: Long, owner: String): Prefix? = synchronized(cache) {
        val entries = cache.getOrPut(binary) { HashMap() }
        val key = Triple(method, call, owner)
        if (!entries.containsKey(key)) entries[key] = read(binary, method, call, owner)
        entries[key]
    }

    private fun read(binary: BinaryFile, method: Long, call: Long, owner: String): Prefix? {
        val native = NativeStaticInitialization.graph(binary, method) ?: return null
        val abi = TargetAbi.of(binary)
        val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
            preservedCalls = native.preservedCalls, abi = abi) ?: return null
        val end = flow.instructions[call]?.takeIf { NativeValueFlow.isCall(it) } ?: return null
        val target = NativeValueFlow.callTarget(end) ?: return null
        val register = NativeValueFlow.Location.Register(abi.javaIntParams[0])
        if (NativeAllocationTypes.forFlow(binary, flow).typeAt(call, register) != owner) return null
        val receiver = flow.pointer(call, register) ?: return null
        val births = receiver.origins.map { when (it) {
            is NativeValueFlow.Origin.Call -> it.address
            is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
            else -> return null
        } }.toSet().takeIf { it.isNotEmpty() } ?: return null
        val extent = NativeAllocationExtent.prove(flow, receiver) ?: return null
        val writes = linkedMapOf<Long, Write>()
        val scalar = NativeScalarFlow(flow)
        for (at in flow.region(births, call)) {
            if (at == call) continue
            val i = flow.instructions[at] ?: return null
            if (NativeValueFlow.isCall(i) && at !in births) return null
            val memory = if (i.arm64) i.args.lastOrNull()?.let { NativeValueFlow.arm64Memory(i, it) }
                         else i.args.firstOrNull()?.let(NativeValueFlow::memory)
            if (memory == null) continue
            if (i.op in setOf("cmp", "test", "nop", "prefetchnta", "prfm")) continue
            if (flow.pointer(at, NativeValueFlow.Location.Register(memory.base)) != receiver) continue
            if (memory.offset == 0L && memory.index == null && memory.bytes == 4) continue // hub header
            val isStore = if (i.arm64) i.op in setOf("str", "strb", "strh", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh")
                          else i.op == "mov"
            if (!isStore || memory.index != null || memory.bytes !in setOf(1, 2, 4, 8) ||
                memory.offset < 4 || memory.offset + memory.bytes > extent.bytes) return null
            val input = if (i.arm64) i.args.first() else i.args.last()
            val pointer = NativeValueFlow.register(input, i.arm64)?.let { flow.pointer(at, it) }
            val self = memory.bytes == 4 && pointer == receiver.copy(encoding = NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
            val number = if (i.arm64 && (input == "wzr" || input == "xzr")) 0L
                else NativeValueFlow.number(input) ?: if (memory.bytes <= 4)
                    scalar.value(at, input)?.takeIf { it.atom == null }?.offset?.toLong() else null
            if (!self && number == null) return null
            val bits = number?.let { if (memory.bytes == 8) it else it and ((1L shl (memory.bytes * 8)) - 1) }
            writes[at] = Write(memory.offset, memory.bytes, if (self) null else bits, self)
        }
        if (writes.isEmpty()) return null
        // Every field must have exactly the same complete write on all allocation paths.
        for (w in writes.values) {
            val last = flow.fieldWrites(call, receiver, w.offset, w.width, births)
            if (last.missing.isNotEmpty() || last.sites.isEmpty() || last.sites.any { writes[it] != w }) return null
        }
        return Prefix(target, writes)
    }
}
