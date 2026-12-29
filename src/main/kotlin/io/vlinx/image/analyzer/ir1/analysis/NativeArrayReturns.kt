package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.RetInsn

/** Bind the actual allocation identity, never the block's possibly stale RAX
 * container or the first array name occurring in generated Java.
 */
internal object NativeArrayReturns {
    fun rewrite(method: Method) {
        if (method.javaMain || method.nativeReturnType?.endsWith("[]") != true) return
        val flow = NativeStaticInitialization.graph(method) ?: return
        val proof = NativeAllocationTypes.forFlow(method.binaryFile, flow).returnedArray() ?: return
        val instructions = method.getBlockNodes().flatMap { it.value.insns }
        val identity = instructions.filterIsInstance<AssignInsn>().filter { it.addr == proof.headerStore }
            .mapNotNull { it.value as? ClassInstanceInfo }.distinctBy { it.toString() }.singleOrNull()
            ?.takeIf { it.name == proof.descriptor } ?: return
        val returns = instructions.filterIsInstance<RetInsn>()
        if (returns.map { it.addr }.toSet() != proof.returns) return
        returns.forEach { it.value = identity }
    }
}
