package io.vlinx.image.analyzer.meta.svm

/**
 * SubstrateVM runtime stub name compatibility across GraalVM 21 and GraalVM 25
 * (proved from SubstrateVM bytecode/source):
 * - Allocation: `ThreadLocalAllocation.slowPathNew*` (G21) / `GenScavengeAllocationSupport.slowNew*` (G25)
 * - Safepoint: `Safepoint.enterSlowPathSafepointCheck` (G21) / `SafepointSlowpath.enterSlowPathSafepointCheckCalleeSavedCCONV` (G25)
 * - Class init: `ClassInitializationInfo.initialize` (G21) / `ClassInitializationInfo.slowPath` (G25)
 */
object SvmRuntimeStubs {
    val SLOW_NEW_INSTANCE_NAMES: Set<String> = setOf(
        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
        "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance"
    )

    val SLOW_NEW_ARRAY_NAMES: Set<String> = setOf(
        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
        "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewArray"
    )

    val SLOW_ALLOCATION_NAMES: Set<String> = SLOW_NEW_INSTANCE_NAMES + SLOW_NEW_ARRAY_NAMES

    fun isSlowNewInstance(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return clean in SLOW_NEW_INSTANCE_NAMES ||
            clean.endsWith(".slowPathNewInstance") ||
            clean.endsWith(".slowNewInstance")
    }

    fun isSlowNewArray(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return clean in SLOW_NEW_ARRAY_NAMES ||
            clean.endsWith(".slowPathNewArray") ||
            clean.endsWith(".slowNewArray")
    }

    fun isSlowAllocation(name: String?): Boolean = isSlowNewInstance(name) || isSlowNewArray(name)

    fun isPreservingSafepoint(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return clean == "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck" ||
            clean == "com.oracle.svm.core.thread.SafepointSlowpath.enterSlowPathSafepointCheckCalleeSavedCCONV" ||
            (clean.startsWith("com.oracle.svm.enterprise.core.") &&
                clean.substringAfterLast('.') == "enterSlowPathSafepointCheckObject")
    }

    fun isAnySafepoint(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return isPreservingSafepoint(clean) ||
            clean.startsWith("com.oracle.svm.core.thread.Safepoint.") ||
            clean.startsWith("com.oracle.svm.core.thread.SafepointSlowpath.")
    }

    fun isClassInitialization(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return clean == "com.oracle.svm.core.classinitialization.ClassInitializationInfo.initialize" ||
            clean == "com.oracle.svm.core.classinitialization.ClassInitializationInfo.slowPath"
    }

    fun isWriteBarrier(name: String?): Boolean {
        if (name == null) return false
        val clean = name.substringBefore('(')
        return clean == "com.oracle.svm.core.genscavenge.graal.BarrierSnippets.postWriteBarrierStub" ||
            clean == "com.oracle.svm.core.genscavenge.graal.BarrierSnippets.arrayRangePostWriteBarrierStub"
    }
}
