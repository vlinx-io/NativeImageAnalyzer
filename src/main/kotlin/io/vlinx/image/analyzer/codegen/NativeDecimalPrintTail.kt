package io.vlinx.image.analyzer.codegen

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir1.analysis.*
import io.vlinx.logging.Logger

/** Outline a terminal, completely inlined bootstrap decimal println region.
 * Native inline metadata identifies the API, but cannot supply its argument or
 * delimit scheduled application effects. Those require native provenance and CFG.
 */
internal object NativeDecimalPrintTail {
    data class Summary(val start: Long, val addresses: Set<Long>, val argument: String, val receiver: Long)

    fun analyze(method: Method): Summary? {
        if (method.entryParameterTypes.values.none { it == "long" }) return null
        val binary = method.binaryFile
        val flow = NativeStaticInitialization.graph(method) ?: return null
        fun fail(reason: String): Summary? {
            if (System.getenv("NIA_CODEGEN_TRACE") != null) Logger.INFO("native-decimal-tail rejected: $reason")
            return null
        }
        fun name(i: NativeValueFlow.Instruction) = NativeValueFlow.number(i.args.first())?.let { binary.svmMapping().getMethodName(it) }?.substringBefore('(')
        val calls = flow.instructions.values.filter { it.op == "call" }
        val frames = calls.associate { it.address to method.getInlineStackAt(it.address).orEmpty() }
        val longFrames = frames.values.flatMap { stack -> stack.filter { it.qualifiedName == "java.lang.Long.toString" } }
        if (longFrames.isEmpty()) return null
        val shape = PlatformMethodLines.select(PlatformMethodLines.methods("java.lang.Long"), "toString", longFrames.map { it.sourceLineNumber }.toSet())
        if (shape?.descriptor != "(J)Ljava/lang/String;" || !shape.isStatic || !shape.isPublic) return fail("bootstrap overload")
        val chains = frames.values.filter { stack -> stack.map { it.qualifiedName }.windowed(3).any {
            it == listOf("java.lang.Long.toString", "java.lang.String.valueOf", "java.io.PrintStream.println") } }
        val sites = chains.map { stack -> stack.dropWhile { it.qualifiedName != "java.io.PrintStream.println" } }.distinct()
        val site = sites.singleOrNull() ?: return fail("inline site")
        fun sameSite(at: Long): Boolean = frames[at]?.let { stack -> stack.takeLast(site.size) == site } == true
        val starts = flow.instructions.values.mapNotNull { i ->
            if (i.op != "neg" || i.args.size != 1 || NativeScalarEntry.width(i.args[0]) != 8) return@mapNotNull null
            val root = NativeScalarEntry.origin(flow, i.address, i.args[0], 8) as? NativeValueFlow.Location.Register ?: return@mapNotNull null
            val index = method.entryParameterTypes.keys.indexOf(root.name)
            if (index < 0 || method.entryParameterTypes[root.name] != "long") null else i.address to "arg$index"
        }
        val (start, argument) = starts.singleOrNull() ?: return fail("original signed input")
        val region = flow.region(setOf(start), Long.MAX_VALUE)
        if (!NativeDecimalDivision.hasWidePairStep(flow, region, 100) || !NativeDecimalDivision.hasNarrowPairStep(flow, region, 100))
            return fail("signed decimal division")
        if (region.any { at -> at != start && flow.predecessors[at].orEmpty().any { it !in region } }) return fail("multiple entries")
        val sinks = calls.filter { it.address in region && name(it) in setOf("java.io.PrintStream.implWriteln", "java.io.PrintStream.writeln") }
        val sink = sinks.singleOrNull()?.takeIf { sameSite(it.address) } ?: return fail("unique output")
        val receiver = flow.pointer(sink.address, NativeValueFlow.Location.Register("rdi"))
        val image = receiver?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: return fail("receiver")
        if (receiver.encoding != NativeValueFlow.Encoding.ADDRESS || binary.heapObjectClassName(image.offset) != "java.io.PrintStream") return fail("receiver type")
        val types = NativeAllocationTypes.forFlow(binary, flow)
        val string = flow.pointer(sink.address, NativeValueFlow.Location.Register("rsi")) ?: return fail("String origin")
        if (types.typeAt(sink.address, NativeValueFlow.Location.Register("rsi")) != "java.lang.String") return fail("fresh String type")
        val stores = flow.instructions.values.filter { i ->
            if (i.address !in region || i.op != "mov") false else NativeValueFlow.memory(i.args[0])?.let { mem ->
                mem.index == null && mem.bytes == 4 && mem.offset > 0 &&
                    flow.pointer(i.address, NativeValueFlow.Location.Register(mem.base)) == string &&
                    NativeValueFlow.register(i.args.last())?.let { flow.pointer(i.address, it)?.encoding } == NativeValueFlow.Encoding.COMPRESSED_REFERENCE
            } == true
        }
        val content = stores.singleOrNull() ?: return fail("String payload store")
        val compressed = flow.pointer(content.address, NativeValueFlow.register(content.args.last())!!)!!
        val bytes = compressed.copy(encoding = NativeValueFlow.Encoding.ADDRESS)
        val contentOffset = NativeValueFlow.memory(content.args.first())!!.offset
        val births = string.origins.mapNotNull { when(it) {
            is NativeValueFlow.Origin.Call -> it.address
            is NativeValueFlow.Origin.ThreadLocalLoad -> it.address
            else -> null
        } }.toSet()
        if (births.size != string.origins.size || births.any { it !in region }) return fail("escaping String")
        val writes = flow.fieldWrites(sink.address, string, contentOffset, 4, births)
        if (writes.missing.isNotEmpty() || writes.sites != setOf(content.address)) return fail("String payload coverage")
        val arrayUses = flow.instructions.values.filter { i -> i.address in region && i.op == "mov" &&
            NativeValueFlow.memory(i.args[0])?.let { m -> m.bytes == 1 && flow.pointer(i.address, NativeValueFlow.Location.Register(m.base)) == bytes } == true }
        if (arrayUses.isEmpty() || arrayUses.any { i ->
                val base = NativeValueFlow.memory(i.args[0])!!.base
                types.typeAt(i.address, NativeValueFlow.Location.Register(base)) != "[B"
            }) return fail("private byte buffer")
        // Verify the image tables themselves; offsets, register names and array
        // contents are obtained from this binary rather than a sample template.
        val tables = flow.instructions.values.filter { it.address in region && it.op == "movsx" }.mapNotNull { i ->
            NativeValueFlow.memory(i.args.last())?.takeIf { it.base == "r14" && it.index != null && it.bytes == 1 && it.scale == 1 }?.let { i.address to it.offset }
        }.toMap()
        val tableBytes = tables.values.distinct().associateWith { offset -> binary.readHeapBytes(offset, 100) }
        fun digits(offset: Long, tens: Boolean): Boolean = (0 until 100).all { n ->
            tableBytes.getValue(offset)[n].toInt() == '0'.code + (if(tens) n / 10 else n % 10)
        }
        if (tables.values.none { digits(it, false) } || tables.values.none { digits(it, true) }) return fail("decimal tables $tables")
        val tableSet = tables.filterValues { digits(it, false) || digits(it, true) }.keys
        for (store in arrayUses) {
            if (NativeValueFlow.number(store.args.last()) == '-'.code.toLong()) continue
            val source = NativeValueFlow.register(store.args.last()) ?: return fail("digit source")
            if (flow.reaching(store.address, source).any { it !in tableSet }) return fail("digit provenance")
        }
        // Every normal return must execute the output exactly once. The normal
        // CFG is distinct from out-of-line implicit exceptions and unwinding.
        val normal = NativeValueFlow.create(flow.instructions.values.toList(), terminatingCalls = flow.terminatingCalls,
            preservedCalls = flow.preservedCalls) ?: return fail("normal CFG")
        val normalReach = normal.region(setOf(start), Long.MAX_VALUE)
        val after = normal.region(setOf(sink.address + sink.size), Long.MAX_VALUE)
        if (sink.address in after) return fail("repeated output")
        for (at in region) {
            val branch = normal.instructions[at] ?: continue
            if (!branch.op.startsWith("j")) continue
            val target = NativeValueFlow.number(branch.args.first()) ?: return fail("indirect exit")
            if (target in normal.instructions) continue
            if (at !in after || !NativeTailSafepoint.canFallThrough(branch.op,
                    normal.instructions[at + branch.size]?.op, binary.svmMapping().getMethodName(target)))
                return fail("unknown external exit")
        }
        val before = normal.region(setOf(start), sink.address)
        if (before.any { it != sink.address && normal.instructions[it]?.op == "ret" }) return fail("output bypass")
        if (region.none { flow.instructions[it]?.op == "ret" }) return fail("no return")
        val allowedCalls = setOf("com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
            "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
            "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewArray",
            "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance",
            "java.util.concurrent.locks.AbstractQueuedSynchronizer.acquire", "java.util.concurrent.locks.AbstractQueuedSynchronizer.release",
            "java.util.concurrent.locks.AbstractQueuedSynchronizer.signalNext", "java.util.concurrent.locks.ReentrantLock\$Sync.tryRelease")
        for (call in calls.filter { it.address in region && it != sink }) {
            val callee = name(call) ?: return fail("unknown call")
            if (NativeTailSafepoint.isPreservingStub(callee)) {
                if (flow.preservedCalls[call.address].isNullOrEmpty()) return fail("safepoint preservation")
            } else if (callee == "java.lang.Thread.interrupt" && call.address !in normalReach && sameSite(call.address)) {
                // PrintStream's InterruptedIOException handler restores interrupt status.
            } else if (call.address in flow.terminatingCalls) {
                if (!sameSite(call.address)) return fail("external exception")
            } else if (callee !in allowedCalls || !sameSite(call.address)) return fail("external effect $callee")
        }
        // Metadata is used only at exact native calls above, never a floor-entry
        // classification of arbitrary scheduled writes.
        val lock = binary.findReachableHeapObject(image.offset, "java.util.concurrent.locks.ReentrantLock\$NonfairSync")
        val lockPointer = lock?.let { NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.ImageObject(it)), NativeValueFlow.Encoding.ADDRESS) }
        val disjoint = NativeMemoryDisjoint(flow)
        for (at in region) {
            val i = flow.instructions.getValue(at)
            if (i.op in setOf("cmp", "test", "lea", "nop") || i.op.startsWith("prefetch")) continue
            val mem = NativeValueFlow.memory(i.args.first()) ?: continue
            if (mem.base == "rsp" || mem.base == "r15") continue
            val owner = flow.pointer(at, NativeValueFlow.Location.Register(mem.base))
            if (owner != null && owner.encoding == NativeValueFlow.Encoding.ADDRESS &&
                (string.origins.containsAll(owner.origins) || bytes.origins.containsAll(owner.origins))) continue
            if (mem.base == "r14" && mem.index == null && lock != null && mem.offset in lock until lock + 20) continue
            if (i.op == "mov" && mem.bytes == 1 && NativeValueFlow.number(i.args.last()) == 0L &&
                (disjoint.excludes(at, mem, string, 16) || disjoint.excludes(at, mem, bytes, 8) ||
                    lockPointer?.let { disjoint.excludes(at, mem, it, 20) } == true)) continue
            if (i.op == "rep stosb") {
                val defs = flow.reaching(at, NativeValueFlow.Location.Register(mem.base))
                val lea = defs.singleOrNull()?.let { flow.instructions[it] }
                val addr = lea?.args?.lastOrNull()?.let(NativeValueFlow::memory)
                val base = if (lea != null && addr != null) flow.pointer(lea.address, NativeValueFlow.Location.Register(addr.base)) else null
                val zero = flow.reaching(at, NativeValueFlow.Location.Register("rax")).singleOrNull()?.let { flow.instructions[it] }
                if (lea?.op == "lea" && addr?.index == null && addr?.offset == 8L &&
                    base != null && base.encoding == NativeValueFlow.Encoding.ADDRESS && bytes.origins.containsAll(base.origins) &&
                    zero?.op == "xor" && zero.args == listOf("rax", "rax")) continue
            }
            return fail("unowned store ${i.address.toString(16)} ${i.mnemonic} ${i.operands}")
        }
        Logger.INFO("Native decimal println proved: ${start.toString(16)} -> ${sink.address.toString(16)}, $argument, ${region.size} instructions")
        return Summary(start, region, argument, image.offset)
    }
}
