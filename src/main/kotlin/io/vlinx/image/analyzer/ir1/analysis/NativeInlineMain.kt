package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping

/** The VM launcher's inline stack identifies the user entry even when main has
 * no standalone native method. Ordinary calls to a method named main do not. */
internal object NativeInlineMain {
    fun owner(stacks: Collection<List<SVMMethodMapping.ResolvedInlineFrame>>): String? {
        val owners = linkedSetOf<String>()
        for (stack in stacks) for ((index, frame) in stack.withIndex()) {
            if (frame.methodName != "main" || frame.className.isBlank()) continue
            var caller = index + 1
            // A direct MethodHandle bridge can remain in the source stack
            // between the application's entry and the VM launcher. It is not
            // an intervening application call to an unrelated main method.
            val bridge = stack.getOrNull(caller)
            if (bridge != null && (bridge.className == "java.lang.invoke.LambdaForm\$DMH" ||
                    bridge.className.startsWith("java.lang.invoke.LambdaForm\$DMH/")) &&
                bridge.methodName in setOf("invokeStatic", "invokeStaticInit")) caller++
            if (stack.getOrNull(caller)?.qualifiedName != "com.oracle.svm.core.JavaMainWrapper.invokeMain") continue
            if (stack.lastOrNull()?.qualifiedName != "com.oracle.svm.core.JavaMainWrapper.runCore0") continue
            owners.add(frame.className)
        }
        return owners.singleOrNull()
    }
}
