package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Recover a field layout from a separately mapped getter. Array cloning is
 * permitted only for reading metadata contents, never as an identity proof. */
internal object NativeHeapGetter {
    private data class CacheKey(val owner: String, val name: String, val reference: Boolean, val arrayContents: Boolean)
    private val caches = java.util.WeakHashMap<BinaryFile, HashMap<CacheKey, NativeFieldRead.Read?>>()

    fun field(binary: BinaryFile, owner: String, name: String, reference: Boolean,
              arrayContents: Boolean = false): NativeFieldRead.Read? {
        val key = CacheKey(owner, name, reference, arrayContents)
        val cache = synchronized(caches) { caches.getOrPut(binary) { HashMap() } }
        synchronized(cache) {
            if (cache.containsKey(key)) return cache[key]
        }
        val computed = computeField(binary, owner, name, reference, arrayContents)
        synchronized(cache) { cache[key] = computed }
        return computed
    }

    private fun computeField(binary: BinaryFile, owner: String, name: String, reference: Boolean,
                             arrayContents: Boolean): NativeFieldRead.Read? {
        val methods = binary.svmMapping().methodsOfClass(owner).filter { it.methodName == name }
        if (methods.isEmpty()) return null
        val abi = io.vlinx.image.analyzer.core.TargetAbi.of(binary)
        val arg0 = abi.javaIntParams[0]
        val retReg = abi.intReturnReg
        val allowedWriteBases = setOf(abi.stackPtrReg, abi.framePointerReg, abi.threadReg)
        return methods.map { method ->
            val native = NativeStaticInitialization.graph(binary, method.address) ?: return null
            val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
                exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
                preservedCalls = native.preservedCalls, abi = abi) ?: return null
            val receiver = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument(arg0)), NativeValueFlow.Encoding.ADDRESS)
            val reads = linkedSetOf<NativeFieldRead.Read>()
            var returns = 0
            for (i in flow.instructions.values) {
                if (NativeValueFlow.isCall(i)) {
                    val target = NativeValueFlow.callTarget(i) ?: return null
                    val callee = binary.svmMapping().getMethodName(target)?.substringBefore('(')
                    if (arrayContents && callee == "com.oracle.svm.core.graal.jdk.SubstrateObjectCloneSnippets.doClone") {
                        reads.add(NativeFieldRead.reference(flow, i.address, arg0, receiver) ?: return null)
                    } else if (NativeAllocationTypes.runtimeExit(callee) == null &&
                        callee?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw") != true) return null
                }
                if (NativeValueFlow.isUnconditionalJump(i) || NativeValueFlow.isConditionalBranch(i)) {
                    val target = NativeValueFlow.branchTarget(i) ?: return null
                    if (target !in flow.instructions && NativeAllocationTypes.runtimeExit(
                            binary.svmMapping().getMethodName(target)?.substringBefore('(')) == null) return null
                }
                if (i.op == "ret") {
                    returns++
                    val read = if (reference) NativeFieldRead.reference(flow, i.address, retReg, receiver)
                        else NativeFieldRead.scalar(flow, i.address, retReg, receiver)
                    if (read != null) reads.add(read)
                    else if (!arrayContents || flow.pointer(i.address, NativeValueFlow.Location.Register(retReg))
                            ?.origins?.all { origin -> origin is NativeValueFlow.Origin.Call &&
                                flow.instructions[origin.address]?.let { call -> NativeValueFlow.callTarget(call)
                                    ?.let { binary.svmMapping().getMethodName(it) }?.substringBefore('(') } ==
                                "com.oracle.svm.core.graal.jdk.SubstrateObjectCloneSnippets.doClone" } != true) return null
                }
                val destination = if (abi.isAarch64) {
                    if (i.op.startsWith("st")) i.args.lastOrNull()?.let { NativeValueFlow.memory(it, arm64 = true) } else null
                } else {
                    if (i.op !in setOf("cmp", "test", "nop", "lea")) i.args.firstOrNull()?.let(NativeValueFlow::memory) else null
                }
                if (destination != null) {
                    // Only stack spills and the runtime's thread-local poll are
                    // allowed. A getter which changes its receiver is unknown.
                    if (destination.base !in allowedWriteBases) return null
                }
            }
            if (returns == 0) return null
            reads.singleOrNull() ?: return null
        }.distinct().singleOrNull()
    }
}
