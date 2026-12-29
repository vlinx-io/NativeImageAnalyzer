package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Locate the VM launcher's argument storage from its actual initialization.
 * Runtime ABI identities select the producer; native stores determine the slot. */
internal object RuntimeMainArguments {
    private const val INITIALIZER = "com.oracle.svm.core.graal.snippets.CEntryPointSnippets"
    private const val PARSER = "com.oracle.svm.core.option.RuntimeOptionParser.parseAndConsumeAllOptions"
    private const val SUPPORT = "com.oracle.svm.core.JavaMainWrapper\$JavaMainSupport"
    private val cache = java.util.WeakHashMap<BinaryFile, Long?>()

    fun slot(binary: BinaryFile): Long? = synchronized(cache) {
        if (cache.containsKey(binary)) cache[binary]
        else discover(binary).also { cache[binary] = it }
    }

    private fun discover(binary: BinaryFile): Long? {
        val mapping = binary.svmMapping()
        val methods = mapping.getMappedMethods().values
        val entry = methods.singleOrNull { it.qualifiedName == "$INITIALIZER.initializeIsolate" } ?: return null
        val parsers = methods.filter { it.qualifiedName == PARSER }.mapTo(hashSetOf()) { it.address }
        if (parsers.isEmpty()) return null
        val candidates = linkedSetOf<Long>()
        val seen = hashSetOf<Long>()
        val todo = ArrayDeque(listOf(entry.address to 0))
        while (todo.isNotEmpty()) {
            val (address, depth) = todo.removeFirst()
            if (!seen.add(address)) continue
            if (seen.size > 16) return null
            val flow = NativeStaticInitialization.graph(binary, address) ?: return null
            candidates.addAll(normalStores(flow.instructions, parsers))
            // The exported entry may delegate to a generated interruptible
            // wrapper. Follow actual same-runtime-owner edges, not fixed PCs.
            if (depth < 2) for (ins in flow.instructions.values) if (NativeValueFlow.isCall(ins)) {
                val target = NativeValueFlow.callTarget(ins) ?: continue
                if (mapping.getMethodInfo(target)?.className == INITIALIZER) todo.add(target to depth + 1)
            }
        }
        val size = Hubs.of(binary).instanceSize(SUPPORT)?.takeIf { it in 8..4096 } ?: return null
        return candidates.filter { slot ->
            slot >= 0 && slot <= binary.getHeapEndOffset() - 4 && slot % 4 == 0L && (4L..size.toLong() - 4 step 4).count { displacement ->
                val start = slot - displacement
                start >= binary.getHeapBaseOffset() && start % 8 == 0L &&
                    binary.heapObjectClassName(start) == SUPPORT
            } == 1
        }.singleOrNull()
    }

    /** A positive layout witness on the parser's normal-return path. This is
     * not an inference about a merged value on exception paths: the initializer
     * remains VM code, and is never emitted as part of the user's main. */
    fun normalStores(instructions: Map<Long, NativeValueFlow.Instruction>, producers: Set<Long>): Set<Long> {
        val slots = linkedSetOf<Long>()
        val arm64 = instructions.values.firstOrNull()?.arm64 == true
        val abi = if (arm64) TargetAbi.DARWIN_AARCH64 else TargetAbi.LINUX_AMD64
        for (call in instructions.values) {
            if (!NativeValueFlow.isCall(call)) continue
            val target = NativeValueFlow.callTarget(call)?.takeIf { it in producers } ?: continue
            val prefix = arrayListOf(call)
            var at = call.address + call.size
            for (step in 0 until 32) {
                val ins = instructions[at] ?: break
                if (NativeValueFlow.isCall(ins) || NativeValueFlow.isUnconditionalJump(ins) ||
                    NativeValueFlow.isConditionalBranch(ins) || ins.op in setOf("ret", "retf", "ud2", "hlt", "brk", "udf"))
                    break
                prefix.add(ins)
                at += ins.size
                val isStore = if (arm64) ins.op in setOf("str", "stur", "stlr") else ins.op == "mov"
                if (!isStore) continue
                val dest = if (arm64) ins.args.lastOrNull()?.let { NativeValueFlow.arm64Memory(ins, it) }
                           else ins.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (dest == null || dest.base != abi.heapBaseReg || dest.index != null || dest.bytes != 4) continue
                val source = NativeValueFlow.register(if (arm64) ins.args.first() else ins.args.last(), arm64) ?: continue
                val flow = NativeValueFlow.create(prefix, abi = abi) ?: continue
                val pointer = flow.pointer(ins.address, source) ?: continue
                if (pointer == NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Call(call.address, target)),
                        NativeValueFlow.Encoding.COMPRESSED_REFERENCE)) slots.add(dest.offset)
            }
        }
        return slots
    }

    fun reads(load: Expr.Load, slot: Long): Boolean {
        if (load.width != 4) return false
        val roots = ExpressionRoots()
        val terms = arrayListOf<Expr>()
        var budget = 128
        fun flatten(value: Expr) {
            if (--budget < 0) return
            val e = roots.resolve(value)
            if (e is Expr.Binary && e.op == BinOp.ADD && e.width == 8) { flatten(e.a); flatten(e.b) }
            else terms.add(e)
        }
        flatten(load.address)
        return budget >= 0 && terms.any { it is Expr.Const } &&
            terms.count { TargetAbi.isHeapBaseEntry(it) } == 1 &&
            terms.all { it is Expr.Const && it.width == 8 || TargetAbi.isHeapBaseEntry(it) } &&
            terms.filterIsInstance<Expr.Const>().sumOf { it.value } == slot
    }
}
