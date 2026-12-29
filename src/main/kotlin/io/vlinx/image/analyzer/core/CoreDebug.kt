package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.logging.Logger

/** 新核心的调试入口：NIA_CORE=1 输出统计，NIA_CORE=2 另外输出完整 SSA。不影响旧流水线的结果。 */
object CoreDebug {
    private val level = System.getenv("NIA_CORE")?.toIntOrNull() ?: 0

    fun report(method: Method) {
        if (level == 0) return
        try {
            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)
            if (flow == null) { Logger.INFO("core-ssa ${method.name}: no native graph"); return }
            val ssa = SsaBuilder(flow, TargetAbi.of(method.binaryFile)).build()
            Logger.INFO("core-ssa ${method.name}: blocks=${ssa.blocks.size} values=${ssa.values.size} unsupported=${ssa.unsupported.size}")
            ssa.unsupported.forEach { Logger.INFO("core-unsupported ${method.name}: $it") }
            if (level >= 2) Logger.INFO("core-dump ${method.name}:\n" + ssa.dump())
        } catch (t: Throwable) {
            Logger.INFO("core-ssa ${method.name}: failed ${t.javaClass.simpleName}: ${t.message}")
        }
    }
}
