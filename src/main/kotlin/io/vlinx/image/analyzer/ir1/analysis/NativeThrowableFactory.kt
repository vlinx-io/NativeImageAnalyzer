package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** ABI of a compiler exception factory with an inlined cause constructor.
 * Infer the cause slot from a separately mapped Throwable(Throwable) body. */
internal object NativeThrowableFactory {
    data class Binding(val type: String, val causeRegister: String)
    private fun entryFlow(binary: BinaryFile, address: Long): NativeValueFlow? {
        val n = NativeStaticInitialization.graph(binary, address) ?: return null
        return NativeValueFlow.create(n.instructions.values.toList(), entryArguments = true,
            exceptionTargets = n.exceptionTargets, terminatingCalls = n.terminatingCalls, preservedCalls = n.preservedCalls, abi = n.abi)
    }
    private fun frames(binary: BinaryFile, address: Long) = binary.svmMapping().let { mapping ->
        val end = mapping.getNextMethodAddr(address)
        mapping.ipEntriesInRange(address, end)
            .flatMap { mapping.getInlineStack(it.absoluteAddress).orEmpty() }
    }
    internal fun causeSlot(binary: BinaryFile): Long? {
        val abi = io.vlinx.image.analyzer.core.TargetAbi.of(binary)
        val arm64 = abi.isAarch64
        val arg0 = abi.javaIntParams[0]
        val arg1 = abi.javaIntParams[1]
        val offsets = linkedSetOf<Long>()
        for (method in binary.svmMapping().methodsOf("java.lang.Throwable", "<init>")) {
            val lines = frames(binary, method.address).filter { it.className == "java.lang.Throwable" && it.methodName == "<init>" }
                .map { it.sourceLineNumber }.filter { it > 0 }.toSet()
            if (PlatformMethodLines.select(PlatformMethodLines.methods("java.lang.Throwable"), "<init>", lines)
                    ?.descriptor != "(Ljava/lang/Throwable;)V") continue
            val flow = entryFlow(binary, method.address) ?: continue
            val receiver = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument(arg0)), NativeValueFlow.Encoding.ADDRESS)
            val cause = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument(arg1)), NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
            for (i in flow.instructions.values) {
                if (arm64) {
                    if (i.op !in setOf("str", "stur", "stlr") || i.args.size != 2) continue
                    val w = NativeValueFlow.arm64AccessWidth(i.op, i.args[0])
                    val memory = NativeValueFlow.memory(i.args[1], true, w) ?: continue
                    val source = NativeValueFlow.register(i.args[0], true) ?: continue
                    if (memory.index == null && w == 4 && memory.offset >= 0 &&
                        flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) == receiver &&
                        flow.pointer(i.address, source) == cause) offsets.add(memory.offset)
                } else {
                    if (i.op != "mov") continue
                    val memory = NativeValueFlow.memory(i.args.first()) ?: continue
                    val source = NativeValueFlow.register(i.args.last()) ?: continue
                    if (memory.index == null && memory.bytes == 4 && memory.offset >= 0 &&
                        flow.pointer(i.address, NativeValueFlow.Location.Register(memory.base)) == receiver &&
                        flow.pointer(i.address, source) == cause) offsets.add(memory.offset)
                }
            }
        }
        return offsets.singleOrNull()
    }
    fun at(binary: BinaryFile, address: Long): Binding? {
        val mapping = binary.svmMapping()
        if (mapping.getMethodInfo(address)?.className != "com.oracle.svm.core.code.FactoryThrowMethodHolder") return null
        val flow = entryFlow(binary, address) ?: return null
        val abi = flow.abi
        val arm64 = abi.isAarch64
        val arg0 = abi.javaIntParams[0]
        val unwinds = flow.instructions.values.filter { i -> NativeValueFlow.isCall(i) && NativeValueFlow.callTarget(i)
            ?.let(mapping::getMethodName)?.substringBefore('(') == "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters" }
        if (unwinds.isEmpty()) return null
        val types = NativeAllocationTypes.forFlow(binary, flow)
        val type = unwinds.map { types.typeAt(it.address, NativeValueFlow.Location.Register(arg0)) ?: return null }
            .distinct().singleOrNull() ?: return null
        val klass = runCatching { Class.forName(type, false, null) }.getOrNull() ?: return null
        if (!Throwable::class.java.isAssignableFrom(klass)) return null
        val frames = frames(binary, address)
        var owner: Class<*>? = klass
        while (owner != null && owner != Any::class.java) {
            val lines = frames.filter { it.className == owner!!.name && it.methodName == "<init>" }
                .map { it.sourceLineNumber }.filter { it > 0 }.toSet()
            if (lines.isEmpty() || PlatformMethodLines.methods(owner.name).filter { it.name == "<init>" && it.lines.containsAll(lines) }
                    .singleOrNull()?.descriptor != "(Ljava/lang/Throwable;)V") return null
            owner = owner.superclass
        }
        val slot = causeSlot(binary) ?: return null
        val registers = linkedSetOf<String>()
        for (unwind in unwinds) {
            val receiver = flow.pointer(unwind.address, NativeValueFlow.Location.Register(arg0)) ?: return null
            val extent = NativeAllocationExtent.prove(flow, receiver) ?: return null
            if (slot + 4 > extent.bytes) return null
            val births = receiver.origins.map { when (it) {
                is NativeValueFlow.Origin.Call -> it.address
                is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
                else -> return null
            } }.toSet()
            val writes = flow.fieldWrites(unwind.address, receiver, slot, 4, births)
            if (writes.missing.isNotEmpty() || writes.sites.isEmpty()) return null
            for (at in writes.sites) {
                val i = flow.instructions.getValue(at)
                val source = NativeValueFlow.register(if (arm64) i.args.first() else i.args.last(), arm64) ?: return null
                val pointer = flow.pointer(at, source) ?: return null
                if (pointer.encoding != NativeValueFlow.Encoding.COMPRESSED_REFERENCE) return null
                registers.add((pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Argument)?.register ?: return null)
            }
        }
        return Binding(type, registers.singleOrNull() ?: return null)
    }
}
