package io.vlinx.image.analyzer.binfile

import io.vlinx.image.analyzer.meta.MetaMethod
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping

/** SVM entry boundaries remain usable when radare2 merges adjacent functions. */
internal object NativeMethodMetadata {
    fun choose(address: Long, decoded: MetaMethod?, mapped: SVMMethodMapping.MethodInfo?, next: Long): MetaMethod? {
        decoded?.takeIf { it.addr == address && it.size > 0 }?.let { return it }
        // getMethodInfo also supports range lookup. Only an exact entry proves
        // that this address starts a method; a containing method is insufficient.
        if (mapped == null || mapped.address != address || next <= address) return null
        val size = next - address
        if (size !in 1L..1_000_000L) return null
        return MetaMethod(address, size.toInt(), mapped.qualifiedName)
    }
}
