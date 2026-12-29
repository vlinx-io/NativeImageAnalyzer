package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Constant reference stores performed by a runtime class initializer. The image's
 * pre-initialization null is not the value observed on entry to that class's main.
 */
internal object NativeStaticInitialization {
    data class Summary(val references: Map<Long, Long>)

    private const val GRAPH_CACHE_MAX_ENTRIES = 8192
    private val graphCaches = java.util.WeakHashMap<BinaryFile, LinkedHashMap<Long, java.lang.ref.SoftReference<NativeValueFlow?>>>()
    private val savedRegisterCaches = java.util.WeakHashMap<BinaryFile, HashMap<Long, Set<String>>>()

    private fun cacheKey(address: Long, discoverSavedRegisters: Boolean): Long =
        if (discoverSavedRegisters) address else address xor Long.MIN_VALUE

    private fun savedRegistersFor(binary: BinaryFile, target: Long): Set<String> {
        val cache = synchronized(savedRegisterCaches) { savedRegisterCaches.getOrPut(binary) { HashMap() } }
        cache[target]?.let { return it }
        val proved = graph(binary, target, false)?.let(NativeSavedRegisters::prove).orEmpty()
        cache[target] = proved
        return proved
    }

    fun graph(method: Method): NativeValueFlow? = graph(method.binaryFile, method.addr)

    /** Raw SVM bounds suffice; do not trigger recursive radare2 method analysis. */
    fun graph(binary: BinaryFile, address: Long, discoverSavedRegisters: Boolean = true): NativeValueFlow? {
        val key = cacheKey(address, discoverSavedRegisters)
        val cache = synchronized(graphCaches) {
            graphCaches.getOrPut(binary) {
                object : LinkedHashMap<Long, java.lang.ref.SoftReference<NativeValueFlow?>>(1024, 0.75f, true) {
                    override fun removeEldestEntry(eldest: MutableMap.MutableEntry<Long, java.lang.ref.SoftReference<NativeValueFlow?>>?): Boolean =
                        size > GRAPH_CACHE_MAX_ENTRIES
                }
            }
        }
        cache[key]?.let { ref ->
            val cached = ref.get()
            if (cached != null) return cached
        }
        val computed = buildGraph(binary, address, discoverSavedRegisters)
        if (computed != null) {
            cache[key] = java.lang.ref.SoftReference(computed)
        }
        return computed
    }

    private fun buildGraph(binary: BinaryFile, address: Long, discoverSavedRegisters: Boolean): NativeValueFlow? {
        val mapping = binary.svmMapping()
        val end = mapping.getNextMethodAddr(address)
        if (end <= address || end - address > 1_000_000) return null
        val abi = io.vlinx.image.analyzer.core.TargetAbi.of(binary)
        val arm64 = abi.isAarch64
        val decoded = binary.getCapstone().disasm(binary.readMemory(address, (end - address).toInt()), address)
            .map { NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr, arm64 = arm64) }
        val native = if (!discoverSavedRegisters && NativeSavedRegisters.isPreservingRuntimeStub(mapping.getMethodName(address)))
            NativeSavedRegisters.normalInstructions(decoded, abi) ?: return null else decoded
        val returns = native.filter { NativeValueFlow.isCall(it) }.associateBy { it.address + it.size }
        val exceptions = HashMap<Long, MutableSet<Long>>()
        for (entry in mapping.exceptionIPEntriesInRange(address, end)) {
            val call = returns[entry.absoluteAddress] ?: run {
                if (System.getenv("NIA_GRAPH_DEBUG") == "1") io.vlinx.logging.Logger.INFO("graph 0x${address.toString(16)}: exception entry at 0x${entry.absoluteAddress.toString(16)} is not after a call")
                return null }
            exceptions.getOrPut(call.address) { linkedSetOf() }.add(entry.absoluteAddress + entry.exceptionOffset)
        }
        val terminating = native.filter { NativeValueFlow.isCall(it) && NativeValueFlow.callTarget(it)?.let { target ->
            val name = mapping.getMethodName(target).orEmpty()
            name.contains("ImplicitExceptions.throw") || name.contains("ExceptionUnwind.unwindException") ||
                name.startsWith("com.oracle.svm.core.code.FactoryThrowMethodHolder.")
        } == true }.map { it.address }.toSet()
        val preserved = if (discoverSavedRegisters) {
            native.filter { NativeValueFlow.isCall(it) }.mapNotNull { call ->
                val target = NativeValueFlow.callTarget(call) ?: return@mapNotNull null
                if (!NativeSavedRegisters.isPreservingRuntimeStub(mapping.getMethodName(target))) return@mapNotNull null
                call.address to savedRegistersFor(binary, target)
            }.toMap()
        } else emptyMap()
        return NativeValueFlow.create(
            native,
            exceptionTargets = exceptions,
            terminatingCalls = terminating,
            preservedCalls = preserved,
            entryPointerRegisters = abi.intParamSet,
            abi = abi
        ).also {
            if (it == null && System.getenv("NIA_GRAPH_DEBUG") == "1") io.vlinx.logging.Logger.INFO("graph 0x${address.toString(16)}: value flow not created") }
    }

    fun summarize(initializer: Method, main: Method): Summary? {
        val init = graph(initializer) ?: return null
        val caller = graph(main) ?: return null
        if (init.instructions.values.any { it.op == "call" && !outputRuntimeCall(initializer, it) }) return null
        val reads = caller.instructions.values.mapNotNull { insn ->
            if (insn.op != "mov") return@mapNotNull null
            NativeValueFlow.memory(insn.args.last())?.takeIf { it.base == "r14" && it.index == null && it.bytes == 4 }?.offset
        }.toSet()
        val fields = LinkedHashMap<Long, Long>()
        for (insn in init.instructions.values) {
            if (insn.op != "mov") continue
            val target = NativeValueFlow.memory(insn.args.first()) ?: continue
            if (target.base != "r14" || target.index != null || target.bytes != 4 || target.offset !in reads) continue
            val array = initializer.binaryFile.findArrayElementAt(target.offset) ?: continue
            if (array.className != "[Ljava.lang.Object;" || array.elementWidth != 4) continue
            if (initializer.binaryFile.readHeapWord(array.instance.offset, target.offset - array.instance.offset) != 0) continue
            val encoded = NativeValueFlow.number(insn.args.last()) ?: continue
            if (encoded <= 0 || encoded > Int.MAX_VALUE) continue
            val reference = encoded shl 3
            if (initializer.binaryFile.getInstanceFromHeap(reference)?.value !is StringInstanceInfo) continue
            if (!everyReturnContainsStore(init, insn.address, target.offset, array.instance.offset)) continue
            // No writes to this static slot in main; unknown user calls could mutate it.
            if (caller.instructions.values.any { native ->
                val memory = NativeValueFlow.memory(native.args.first())
                val writesField = native.op !in setOf("cmp", "test", "lea", "nop") && memory?.base == "r14" &&
                    memory.index == null && memory.offset < target.offset + 4 && memory.offset + memory.bytes > target.offset
                writesField || (native.op == "call" && !outputRuntimeCall(main, native))
            }) continue
            if (!preservedBeforeReads(caller, target.offset) { pointer ->
                val image = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject
                image != null && main.binaryFile.getInstanceFromHeap(image.offset)?.value is
                    io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo &&
                    main.binaryFile.readHeapWord(image.offset, 0)?.and(1) == 0
            }) continue
            fields[target.offset] = reference
        }
        return fields.takeIf { it.isNotEmpty() }?.let(::Summary)
    }

    /** Literal initializer output can be emitted as a sequence only if every
     * normal return executes each output site once, in that order. */
    fun orderedOnce(flow: NativeValueFlow, sites: List<Long>): Boolean {
        if (sites.isEmpty()) return false
        val entry = flow.instructions.keys.minOrNull() ?: return false
        fun reaches(start: Long, target: Long, excluded: Long? = null): Boolean {
            val todo = ArrayDeque<Long>(); todo.add(start)
            val seen = HashSet<Long>()
            while (todo.isNotEmpty()) {
                val at = todo.removeLast()
                if (at == excluded || !seen.add(at)) continue
                if (at == target) return true
                todo.addAll(flow.successors[at].orEmpty())
            }
            return false
        }
        if (sites.any { !reaches(entry, it) || flow.successors[it].orEmpty().any { next -> reaches(next, it) } }) return false
        if (sites.zipWithNext().any { (first, next) -> reaches(entry, next, first) }) return false
        val returns = flow.instructions.values.filter { it.op == "ret" && reaches(entry, it.address) }
        return returns.isNotEmpty() && returns.none { reaches(entry, it.address, sites.last()) }
    }

    private fun preservedBeforeReads(flow: NativeValueFlow, field: Long, aligned: (NativeValueFlow.Pointer) -> Boolean): Boolean {
        val todo = ArrayDeque<Long>()
        flow.instructions.values.filter { it.op == "mov" && NativeValueFlow.memory(it.args.last())?.let { m ->
            m.base == "r14" && m.index == null && m.offset == field
        } == true }.forEach { todo.add(it.address) }
        val owners = flow.instructions.values.filter { it.op == "lea" }.mapNotNull {
            val m = NativeValueFlow.memory(it.args.last()) ?: return@mapNotNull null
            if (m.base != "r14" || m.index != null) null else
                NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.ImageObject(m.offset)), NativeValueFlow.Encoding.ADDRESS)
        }.toSet()
        val seen = HashSet<Long>()
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (!seen.add(at)) continue
            val insn = flow.instructions.getValue(at)
            val memory = NativeValueFlow.memory(insn.args.first())
            if (insn.op !in setOf("cmp", "test", "lea", "nop") && memory != null && memory.base !in setOf("rsp", "r15")) {
                val base = if (memory.base == "r14" && memory.index == null) 0L else {
                    val pointer = flow.pointer(at, NativeValueFlow.Location.Register(memory.base))
                    if (memory.index != null || pointer?.encoding != NativeValueFlow.Encoding.ADDRESS) null
                    else (pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset
                }
                val direct = base != null && (base + memory.offset + memory.bytes <= field || base + memory.offset >= field + 4)
                if (!direct && owners.none { NativeGcMetadata(flow).isCardWrite(at, it, 1, knownAligned = aligned(it)) }) return false
            }
            todo.addAll(flow.predecessors[at].orEmpty())
        }
        return true
    }

    private fun outputRuntimeCall(method: Method, insn: NativeValueFlow.Instruction): Boolean {
        val target = NativeValueFlow.number(insn.args.first()) ?: return false
        val mapping = method.binaryFile.svmMapping()
        val name = mapping.getMethodName(target)?.substringBefore('(') ?: return false
        if (name in setOf("java.io.PrintStream.println", "java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln")) return true
        if (name.startsWith("com.oracle.svm.core.snippets.ExceptionUnwind.unwindException")) return true
        val stack = mapping.getInlineStack(insn.address + insn.size).orEmpty()
        // Locking, exception cleanup and interrupt restoration are part of the
        // native implementation of println, not arbitrary calls in the initializer.
        return stack.any { it.className == "java.io.PrintStream" && it.methodName == "println" } &&
            (name in setOf("java.util.concurrent.locks.AbstractQueuedSynchronizer.acquire",
                "java.util.concurrent.locks.AbstractQueuedSynchronizer.release",
                "java.util.concurrent.locks.AbstractQueuedSynchronizer.signalNext", "java.lang.Thread.interrupt") ||
                name.startsWith("com.oracle.svm.core.code.FactoryThrowMethodHolder.") ||
                name.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw"))
    }

    /** Only direct null tests of a proven non-null static reference. */
    fun nonNullBranches(flow: NativeValueFlow, references: Map<Long, Long>): Map<Long, Boolean> {
        val result = LinkedHashMap<Long, Boolean>()
        for (branch in flow.instructions.values) {
            if (branch.op !in setOf("je", "jne", "jz", "jnz")) continue
            val test = flow.predecessors[branch.address].orEmpty().singleOrNull()?.let { flow.instructions[it] } ?: continue
            if (test.op != "test" || test.args.size != 2 || test.args[0] != test.args[1]) continue
            val reg = NativeValueFlow.register(test.args[0]) ?: continue
            val load = flow.reaching(test.address, reg).singleOrNull()?.let { flow.instructions[it] } ?: continue
            if (load.op != "mov" || load.args[0] != test.args[0] ||
                test.args[0] !in setOf("eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d")) continue
            val source = NativeValueFlow.memory(load.args.last()) ?: continue
            if (source.base == "r14" && source.index == null && source.bytes == 4 && references[source.offset] != null)
                result[branch.address] = branch.op in setOf("jne", "jnz")
        }
        return result
    }

    internal fun everyReturnContainsStore(flow: NativeValueFlow, store: Long, offset: Long, objectBase: Long): Boolean {
        val returns = flow.instructions.values.filter { it.op == "ret" && flow.predecessors[it.address].orEmpty().isNotEmpty() }
        if (returns.isEmpty()) return false
        val abi = flow.abi
        for (ret in returns) {
            val todo = ArrayDeque<Long>(); todo.add(ret.address)
            val seen = HashSet<Long>(); var found = false
            while (todo.isNotEmpty()) {
                val at = todo.removeLast()
                if (!seen.add(at)) continue
                if (at == store) { found = true; continue }
                val insn = flow.instructions.getValue(at)
                if (NativeValueFlow.isCall(insn)) return false
                val memory = if (insn.arm64) {
                    if (insn.op in setOf("str", "strb", "strh", "stp", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh"))
                        insn.args.lastOrNull()?.let { NativeValueFlow.arm64Memory(insn, it) }
                    else null
                } else {
                    insn.args.firstOrNull()?.let(NativeValueFlow::memory)
                }
                if (insn.op !in setOf("cmp", "test", "lea", "nop") && memory != null &&
                    memory.base !in setOf(abi.stackPtrReg, abi.threadReg)) {
                    val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.ImageObject(objectBase)), NativeValueFlow.Encoding.ADDRESS)
                    val directOffset = if (memory.base == abi.heapBaseReg && memory.index == null) memory.offset else null
                    val disjoint = directOffset != null && (directOffset + memory.bytes <= offset || directOffset >= offset + 4)
                    if (!disjoint && !NativeMemoryDisjoint(flow).excludes(at, memory, owner, offset - objectBase + 4) &&
                        !NativeGcMetadata(flow).isCardWrite(at, owner, offset - objectBase + 4)) return false
                }
                val previous = flow.predecessors[at].orEmpty()
                if (previous.isEmpty()) return false
                todo.addAll(previous)
            }
            if (!found) return false
        }
        return true
    }
}
