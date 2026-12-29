package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** A cause constructor followed by an unwind of that same allocation. This is
 * a value binding, not permission to discard the preceding allocation region. */
internal object NativeThrowableCause {
    data class Binding(val constructor: Long, val unwind: Long, val type: String)

    fun at(method: Method, native: NativeValueFlow, constructor: Long): Binding? {
        val binary = method.binaryFile
        fun name(at: Long): String? = native.instructions[at]?.takeIf { it.op == "call" }?.args?.firstOrNull()
            ?.let(NativeValueFlow::number)?.let { binary.svmMapping().getMethodName(it)?.substringBefore('(') }
        if (name(constructor) != "java.lang.Throwable.<init>") return null
        val type = NativeAllocationTypes.forFlow(binary, native).typeAt(constructor,
            NativeValueFlow.Location.Register("rdi")) ?: return null
        val klass = runCatching { Class.forName(type, false, null) }.getOrNull() ?: return null
        if (!Throwable::class.java.isAssignableFrom(klass)) return null

        val at = NativeThrowObject.unwind(native, constructor) {
            name(it) == "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters"
        } ?: return null

        val frames = listOf(constructor, at).flatMap {
            binary.svmMapping().getInlineStack(it + native.instructions.getValue(it).size).orEmpty()
        }
        // Match the actual bootstrap constructor overload at each inlined
        // superclass layer. In particular Exception(Throwable) differs from
        // Exception(String); a class name alone proves neither overload.
        var owner: Class<*>? = klass
        while (owner != null && owner != Throwable::class.java) {
            val lines = frames.filter { it.className == owner!!.name && it.methodName == "<init>" }
                .map { it.sourceLineNumber }.filter { it > 0 }.toSet()
            val shapes = PlatformMethodLines.methods(owner.name).filter {
                it.name == "<init>" && it.lines.containsAll(lines)
            }
            if (lines.isEmpty() || shapes.singleOrNull()?.descriptor != "(Ljava/lang/Throwable;)V") return null
            owner = owner.superclass
        }
        val target = NativeValueFlow.number(native.instructions.getValue(constructor).args.first()) ?: return null
        val end = binary.svmMapping().getNextMethodAddr(target)
        if (end <= target) return null
        val lines = binary.svmMapping().ipEntriesInRange(target, end)
            .flatMap { binary.svmMapping().getInlineStack(it.absoluteAddress).orEmpty() }
            .filter { it.className == "java.lang.Throwable" && it.methodName == "<init>" }
            .map { it.sourceLineNumber }.filter { it > 0 }.toSet()
        if (PlatformMethodLines.select(PlatformMethodLines.methods("java.lang.Throwable"), "<init>", lines)
                ?.descriptor != "(Ljava/lang/Throwable;)V") return null
        return Binding(constructor, at, type)
    }
}
