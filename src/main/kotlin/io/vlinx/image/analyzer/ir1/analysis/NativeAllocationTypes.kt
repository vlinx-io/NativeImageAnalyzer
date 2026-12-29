package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Object types established by native hub stores or typed allocation stubs.
 * This proves a Java reference type, not its fields, contents, or array length.
 */
internal class NativeAllocationTypes(
    private val flow: NativeValueFlow,
    private val hubType: (Long) -> String?,
    private val allocationCall: (Long) -> Boolean?,
    // true: a runtime tail exit preserves RAX; false: it never returns;
    // null: unknown target, so a whole-method return type cannot be proved.
    private val externalExit: (Long) -> Boolean? = { null }
) {
    private var abi: io.vlinx.image.analyzer.core.TargetAbi = flow.abi
    private fun withAbi(targetAbi: io.vlinx.image.analyzer.core.TargetAbi): NativeAllocationTypes {
        abi = targetAbi
        return this
    }
    companion object {
        fun runtimeExit(name: String?): Boolean? = when {
            NativeTailSafepoint.isPreservingStub(name) -> true
            name in setOf("com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
                "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError") -> false
            else -> null
        }

        /** Keep full-flow image-hub evidence while proving one acyclic
         * allocation lifetime. No object identity or coverage fact is imported. */
        fun forRegion(binary:BinaryFile,full:NativeValueFlow,local:NativeValueFlow):NativeAllocationTypes? {
            return forFlow(binary,local).withRegionHeaders(full)
        }

        fun forFlow(binary: BinaryFile, flow: NativeValueFlow): NativeAllocationTypes {
            fun name(target: Long) = binary.svmMapping().getMethodName(target)?.substringBefore('(')
            return NativeAllocationTypes(flow, { hub ->
                if (binary.heapObjectClassName(hub) == "java.lang.Class") binary.resolveClassNameFromHubOffset(hub) else null
            }, { target ->
                val n = name(target)
                when {
                    io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(n) -> true
                    io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(n) -> false
                    else -> null
                }
            }, { runtimeExit(name(it)) }).withAbi(io.vlinx.image.analyzer.core.TargetAbi.of(binary))
        }
    }

    private val arm64 get() = abi.isAarch64
    private val arg0 get() = abi.javaIntParams[0]
    private val arg1 get() = abi.javaIntParams[1]
    private val retReg get() = abi.intReturnReg

    fun withRegionHeaders(full:NativeValueFlow):NativeAllocationTypes? {
            if(flow.instructions.any{(at,i)->full.instructions[at]!=i})return null
            val result=NativeAllocationTypes(flow,hubType,allocationCall,externalExit).withAbi(abi)
            val facts=hashMapOf<Pair<Long,String>,NativeValueFlow.Pointer>()
            val arg0 = abi.intArgReg(0)
            for(i in flow.instructions.values) {
                val operands = if (NativeValueFlow.isCall(i)) listOf(arg0)
                else if (arm64 && i.op in setOf("str", "stur", "stlr") && i.args.size == 2 &&
                    NativeValueFlow.memory(i.args[1], true, NativeValueFlow.arm64AccessWidth(i.op, i.args[0]))?.let { it.offset == 0L && it.bytes == 4 && it.index == null } == true) listOf(i.args[0])
                else if (!arm64 && i.op == "mov" && i.args.size == 2 && NativeValueFlow.memory(i.args[0])?.let { it.offset == 0L && it.bytes == 4 && it.index == null } == true) listOf(i.args[1])
                else emptyList()
                for(operand in operands) {
                    val register=NativeValueFlow.register(operand, arm64)?:continue
                    val value=full.pointer(i.address,register)?:continue
                    if(value.encoding==NativeValueFlow.Encoding.OBJECT_HEADER && value.origins.singleOrNull() is NativeValueFlow.Origin.ImageObject)facts[i.address to register.name]=value
                }
            }
            result.provedHeaders=facts
            return result
    }

    private var provedHeaders:Map<Pair<Long,String>,NativeValueFlow.Pointer> = emptyMap()
    private val reachable = reach(flow, flow.instructions.keys.minOrNull()!!)
    private val cuts = HashMap<Long, NativeValueFlow?>()

    private fun reach(graph: NativeValueFlow, start: Long): Set<Long> {
        val found = HashSet<Long>(); val todo = ArrayDeque<Long>(); todo.add(start)
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (found.add(at)) todo.addAll(graph.successors[at].orEmpty())
        }
        return found
    }

    private fun header(before: Long, operand: String): String? {
        val register = NativeValueFlow.register(operand, arm64) ?: return null
        val value = flow.pointer(before, register) ?: provedHeaders[before to register.name] ?: return null
        if (value.encoding != NativeValueFlow.Encoding.OBJECT_HEADER) return null
        val hub = value.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: return null
        return hubType(hub.offset)
    }

    private fun isCyclic(at: Long): Boolean = flow.successors[at].orEmpty().any { at in reach(flow, it) }

    /** Partial consumer facts, not a source-level signature for the runtime stub.
     * SVM's array allocation accepts its signed int length in the second integer arg (ESI / W1).
     */
    fun arrayLengthCalls(): Map<Long, Map<String, String>> = flow.instructions.values.mapNotNull { insn ->
        if (!NativeValueFlow.isCall(insn)) return@mapNotNull null
        val target = NativeValueFlow.callTarget(insn) ?: return@mapNotNull null
        if (allocationCall(target) != true || header(insn.address, arg0)?.startsWith("[") != true) return@mapNotNull null
        insn.address to mapOf(arg1 to "int")
    }.toMap()

    /** Removing the hub write must remove this allocation from the returned
     * value. Other allocation paths may remain (notably the slow allocation).
     * An unknown value after the cut is not proof of absence.
     */
    private fun covered(before: Long, location: NativeValueFlow.Location, origin: NativeValueFlow.Origin, store: Long): Boolean {
        if (store !in cuts) cuts[store] = NativeValueFlow.create(flow.instructions.values.filter { it.address != store },
            exceptionTargets = flow.exceptionTargets.filterKeys { it != store }.mapValues { it.value - store },
            terminatingCalls = flow.terminatingCalls - store, preservedCalls = flow.preservedCalls - store, abi = abi)
        val cut = cuts[store] ?: return false
        if (before !in reach(cut, cut.instructions.keys.minOrNull()!!)) return true
        val after = cut.pointer(before, location) ?: return false
        return origin !in after.origins
    }

    fun typeAt(before: Long, location: NativeValueFlow.Location): String? = typeAt(before, location, NativeValueFlow.Encoding.ADDRESS)

    /** A stored compressed reference retains the same allocation identity.
     * Plain 32-bit numbers and merely truncated native addresses do not qualify. */
    fun compressedTypeAt(before: Long, location: NativeValueFlow.Location): String? =
        typeAt(before, location, NativeValueFlow.Encoding.COMPRESSED_REFERENCE)

    private fun typeAt(before: Long, location: NativeValueFlow.Location, encoding: NativeValueFlow.Encoding): String? {
        if (before !in reachable) return null
        val pointer = flow.pointer(before, location) ?: return null
        if (pointer.encoding != encoding || pointer.origins.isEmpty()) return null
        val types = linkedSetOf<String>()
        for (origin in pointer.origins) {
            when (origin) {
                is NativeValueFlow.Origin.Call -> {
                    val target = origin.target ?: return null
                    val array = allocationCall(target) ?: return null
                    val type = header(origin.address, arg0) ?: return null
                    if (type.startsWith("[") != array) return null
                    types.add(type)
                }
                is NativeValueFlow.Origin.ThreadLocalLoad -> {
                    // A static allocation site in a loop can stand for several
                    // lifetimes; a preceding iteration's hub is insufficient.
                    if (isCyclic(origin.address)) return null
                    val local = NativeValueFlow.Pointer(setOf(origin), NativeValueFlow.Encoding.ADDRESS)
                    val stores = flow.region(setOf(origin.address), before).mapNotNull { at ->
                        val insn = flow.instructions.getValue(at)
                        if (arm64) {
                            if (insn.op !in setOf("str", "stur", "stlr") || insn.args.size != 2) return@mapNotNull null
                            val w = NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])
                            val memory = NativeValueFlow.memory(insn.args[1], true, w) ?: return@mapNotNull null
                            if (memory.index != null || memory.offset != 0L ||
                                flow.pointer(at, NativeValueFlow.Location.Register(memory.base)) != local) return@mapNotNull null
                            if (w != 4) return null
                            at to (header(at, insn.args[0]) ?: return null)
                        } else {
                            val memory = insn.args.firstOrNull()?.let(NativeValueFlow::memory) ?: return@mapNotNull null
                            if (memory.index != null || memory.offset != 0L ||
                                flow.pointer(at, NativeValueFlow.Location.Register(memory.base)) != local) return@mapNotNull null
                            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
                            if (insn.op in setOf("cmp", "test", "nop") || insn.op.startsWith("prefetch")) return@mapNotNull null
                            if (insn.op != "mov" || memory.bytes != 4 || effects.reads.isEmpty()) return null
                            at to (header(at, insn.args.last()) ?: return null)
                        }
                    }
                    val (store, type) = stores.singleOrNull() ?: return null
                    if (!covered(before, location, origin, store)) return null
                    types.add(type)
                }
                else -> return null
            }
        }
        return types.singleOrNull()
    }

    private fun returnSites(): List<NativeValueFlow.Instruction>? {
        val returns = flow.instructions.values.filter { it.op == "ret" && it.address in reachable }.toMutableList()
        for (insn in flow.instructions.values.filter { it.address in reachable && (NativeValueFlow.isUnconditionalJump(it) || NativeValueFlow.isConditionalBranch(it)) }) {
            val target = NativeValueFlow.branchTarget(insn) ?: return null
            if (target in flow.instructions) continue
            when (externalExit(target)) {
                true -> returns.add(insn)
                false -> Unit
                null -> return null
            }
        }
        return returns.takeIf { it.isNotEmpty() }
    }

    fun returnedType(): String? {
        val returns = returnSites() ?: return null
        return returns.map { typeAt(it.address, NativeValueFlow.Location.Register(retReg)) ?: return null }.distinct().singleOrNull()
    }

    data class ArrayReturn(val descriptor: String, val headerStore: Long, val returns: Set<Long>)

    /** One array allocation with optional mutually exclusive slow allocation.
     * Match both lengths as native values; type equality alone cannot identify
     * the returned object when different arrays share a component type.
     */
    fun returnedArray(): ArrayReturn? {
        val type = returnedType()?.takeIf { it.startsWith("[") } ?: return null
        val sites = returnSites() ?: return null
        val origins = sites.flatMap { flow.pointer(it.address, NativeValueFlow.Location.Register(retReg))?.origins ?: return null }.toSet()
        val fast = origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().singleOrNull() ?: return null
        val slow = origins.filterIsInstance<NativeValueFlow.Origin.Call>()
        if (slow.size > 1 || origins.size != slow.size + 1) return null
        val owner = NativeValueFlow.Pointer(setOf(fast), NativeValueFlow.Encoding.ADDRESS)
        fun stores(offset: Long) = flow.instructions.values.filter { insn ->
            if (arm64) {
                if (insn.address !in reachable || insn.op !in setOf("str", "stur", "stlr") || insn.args.size != 2) return@filter false
                val w = NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])
                val memory = NativeValueFlow.memory(insn.args[1], true, w)
                memory != null && memory.index == null && memory.offset == offset && w == 4 &&
                    flow.pointer(insn.address, NativeValueFlow.Location.Register(memory.base)) == owner
            } else {
                val memory = insn.args.firstOrNull()?.let(NativeValueFlow::memory)
                insn.address in reachable && insn.op == "mov" && memory != null && memory.index == null &&
                    memory.offset == offset && memory.bytes == 4 &&
                    flow.pointer(insn.address, NativeValueFlow.Location.Register(memory.base)) == owner
            }
        }
        val valIdx = if (arm64) 0 else 1
        val headerInsn = stores(0).singleOrNull()?.takeIf { header(it.address, it.args[valIdx]) == type } ?: return null
        val length = stores(4).singleOrNull() ?: return null
        if (sites.any { !covered(it.address, NativeValueFlow.Location.Register(retReg), fast, length.address) }) return null
        if (slow.isNotEmpty()) {
            val call = slow.single()
            if (call.address in reach(flow, headerInsn.address) || headerInsn.address in reach(flow, call.address)) return null
            val arg1Width32 = if (arm64) "w1" else "esi"
            val first = NativeScalarEntry.origin(flow, length.address, length.args[valIdx], 4)
            val second = NativeScalarEntry.origin(flow, call.address, arg1Width32, 4)
            val sameEntry = first != null && first == second
            val scalar = NativeScalarFlow(flow)
            val value = scalar.value(length.address, length.args[valIdx])
            val sameValue = value != null && value == scalar.value(call.address, arg1Width32)
            if (!sameEntry && !sameValue) return null
        }
        // A tail safepoint must have the ordinary RET immediately beside it,
        // so both native return paths have a representable Java return site.
        if (sites.any { it.op != "ret" && flow.instructions[it.address + it.size]?.op != "ret" }) return null
        return ArrayReturn(type, headerInsn.address, sites.filter { it.op == "ret" }.mapTo(linkedSetOf()) { it.address })
    }
}
