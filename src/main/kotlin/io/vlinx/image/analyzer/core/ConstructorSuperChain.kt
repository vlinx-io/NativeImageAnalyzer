package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** Inline constructor frames must follow the independently decoded hub hierarchy. */
internal object ConstructorSuperChain {
    fun platformFrames(owner: String, ancestors: List<String>, stacks: Collection<List<ResolvedInlineFrame>>): List<ResolvedInlineFrame> {
        if (ancestors.isEmpty()) return emptyList()
        val expected = (listOf(owner) + ancestors).reversed()
        return stacks.mapNotNull { stack ->
            stack.indices.firstOrNull { start ->
                start + expected.size <= stack.size && expected.indices.all { i ->
                    val frame = stack[start + i]
                    frame.methodName == "<init>" && frame.className == expected[i]
                }
            }?.let { stack[it] }
        }
    }

    private const val MARKER = "nia\$ConstructorBridge"
    fun call(parent: String): String = "super(($parent.$MARKER) null); "
    fun allocation(owner: String): String = "new $owner(($owner.$MARKER) null)"

    /** Bypass already-inlined user initialization without colliding with real constructors. */
    fun members(owner: String, next: String?): List<String> = listOf(
        "static final class $MARKER {}",
        "${owner.substringAfterLast('.')}($MARKER unused) { ${next?.let(::call) ?: "super(); "}}",
    )
}
