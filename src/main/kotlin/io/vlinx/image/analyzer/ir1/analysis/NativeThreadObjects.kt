package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer

/** Thread receiver and image Runnable identity, independent of compiler-generated
 * lambda names. Only the public Thread(Runnable) overload is accepted here. */
internal object NativeThreadObjects {
    data class Task(val constructor: Long, val receiver: NativeValueFlow.Pointer, val image: Long,
                    val run: Long, val operations: Map<Long, String>)
    fun discover(method: Method): List<Task> {
        val binary = method.binaryFile
        val mapping = binary.svmMapping()
        fun name(target: Long) = mapping.getMethodName(target)?.substringBefore('(')
        val calls = (0 until method.getAsmInsnsSize()).mapNotNull(method::getAsmInsnByIndex)
            .filter { it.mnemonic == "call" }.mapNotNull { i -> NativeValueFlow.number(i.opStr)?.let { i.address to it } }.toMap()
        if (calls.values.none { name(it) == "java.lang.Thread.<init>" }) return emptyList()
        val flow = NativeStaticInitialization.graph(method) ?: return emptyList()
        val types = NativeAllocationTypes.forFlow(binary, flow)
        val hierarchy by lazy { TypeHierarchyAnalyzer(binary).analyze() }
        fun runnable(owner: String, seen: MutableSet<String> = hashSetOf()): Boolean {
            if (owner == "java.lang.Runnable") return true
            if (!seen.add(owner)) return false
            val info = hierarchy[owner] ?: return false
            return (info.interfaces + listOfNotNull(info.superClassName)).any { runnable(it, seen) }
        }
        return calls.mapNotNull { (at, target) ->
            if (name(target) != "java.lang.Thread.<init>") return@mapNotNull null
            val lines = mapping.getInlineStack(at + flow.instructions.getValue(at).size).orEmpty()
                .filter { it.className == "java.lang.Thread" && it.methodName == "<init>" }
                .map { it.sourceLineNumber }.toSet()
            val shape = PlatformMethodLines.methods("java.lang.Thread").filter {
                it.name == "<init>" && it.isPublic && it.lines.containsAll(lines)
            }.singleOrNull() ?: return@mapNotNull null
            if (lines.isEmpty() || shape.descriptor != "(Ljava/lang/Runnable;)V") return@mapNotNull null
            // The substituted native constructor may not retain the Java
            // descriptor's register layout. Follow its task argument through
            // the actual initializeNewThread calls instead of assuming R8.
            val ctorNative = NativeStaticInitialization.graph(binary, target) ?: return@mapNotNull null
            val ctor = NativeValueFlow.create(ctorNative.instructions.values.toList(), entryArguments = true,
                exceptionTargets = ctorNative.exceptionTargets, terminatingCalls = ctorNative.terminatingCalls,
                preservedCalls = ctorNative.preservedCalls) ?: return@mapNotNull null
            val initializers = ctor.instructions.values.filter { it.op == "call" && NativeValueFlow.number(it.args.first())?.let(::name) ==
                "com.oracle.svm.core.thread.JavaThreads.initializeNewThread" }
            if (initializers.isEmpty()) return@mapNotNull null
            val taskRegisters = initializers.map { init ->
                val pointer = ctor.pointer(init.address, NativeValueFlow.Location.Register("rdx")) ?: return@mapNotNull null
                if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS) return@mapNotNull null
                (pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Argument)?.register ?: return@mapNotNull null
            }.distinct()
            val taskRegister = taskRegisters.singleOrNull() ?: return@mapNotNull null
            if (types.typeAt(at, NativeValueFlow.Location.Register("rdi")) != "java.lang.Thread") return@mapNotNull null
            val receiver = flow.pointer(at, NativeValueFlow.Location.Register("rdi")) ?: return@mapNotNull null
            val task = flow.pointer(at, NativeValueFlow.Location.Register(taskRegister)) ?: return@mapNotNull null
            if (task.encoding != NativeValueFlow.Encoding.ADDRESS) return@mapNotNull null
            val image = (task.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset ?: return@mapNotNull null
            val owner = binary.heapObjectClassName(image)?.takeIf { runnable(it) } ?: return@mapNotNull null
            val run = mapping.getMappedMethods().values.singleOrNull { it.className == owner && it.methodName == "run" }
                ?.address ?: return@mapNotNull null
            val operations = linkedMapOf<Long, String>()
            for ((call, dest) in calls) {
                if (flow.pointer(call, NativeValueFlow.Location.Register("rdi")) != receiver) continue
                val operation = when (name(dest)) {
                    "java.lang.Thread.setDaemon" -> when (NativeWordConstant.value(flow, call, "rsi")) {
                        0L -> "setDaemon(false)"; 1L -> "setDaemon(true)"; else -> null
                    }
                    "java.lang.Thread.start" -> "start()"
                    "com.oracle.svm.core.thread.JavaThreads.join" ->
                        if (NativeWordConstant.value(flow, call, "rsi") == 0L) "join()" else null
                    else -> null
                }
                if (operation != null) operations[call] = operation
            }
            Task(at, receiver, image, run, operations)
        }
    }
}
