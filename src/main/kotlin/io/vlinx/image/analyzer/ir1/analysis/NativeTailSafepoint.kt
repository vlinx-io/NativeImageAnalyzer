package io.vlinx.image.analyzer.ir1.analysis

/** A conditional tail safepoint and the adjacent RET return the same Java
 * value. The runtime may relocate an object root, but preserves its identity.
 * This does not authorize ignoring arbitrary unresolved conditional branches.
 */
internal object NativeTailSafepoint {
    fun isPreservingStub(name: String?): Boolean =
        io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isPreservingSafepoint(name)

    fun canFallThrough(op: String, nextOp: String?, targetName: String?): Boolean =
        ((op.startsWith("j") && op != "jmp") || op.startsWith("b.") || op in setOf("cbz", "cbnz", "tbz", "tbnz")) &&
            nextOp == "ret" && isPreservingStub(targetName)
}
