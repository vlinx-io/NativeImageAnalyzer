package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.meta.svm.SVMCodeInfoDecoder
import io.vlinx.logging.Logger

/**
 * 从 codeInfoEncodings 中提取的 exceptionOffset 信息重建异常处理区域。
 *
 * 每个 safepoint IP 可能关联一个异常处理器偏移量。
 * 此分析器将连续的、指向同一处理器的 IP 合并为异常区域（try 块），
 * 并记录对应的处理器地址（catch 块入口）。
 */
class ExceptionRegionAnalyzer {

    /**
     * 异常处理区域，对应一个 try-catch 块。
     *
     * @param tryStartAddr try 块的起始地址（第一个受保护的 IP）
     * @param tryEndAddr try 块的结束地址（最后一个受保护的 IP）
     * @param handlerAddr catch 块的入口地址
     */
    data class ExceptionRegion(
        val tryStartAddr: Long,
        val tryEndAddr: Long,
        val handlerAddr: Long
    )

    companion object {
        /**
         * 从方法地址范围内的 IP 条目中提取异常处理区域。
         *
         * 算法：
         * 1. 过滤出方法范围内有 exceptionOffset != 0 的 IP 条目
         * 2. 计算每个 IP 的异常处理器绝对地址 = IP绝对地址 + exceptionOffset
         * 3. 将连续且指向同一处理器的 IP 合并为一个异常区域
         *
         * @param allIPEntries 全局 IP 条目列表
         * @param methodStartAddr 方法起始地址
         * @param methodEndAddr 方法结束地址
         * @return 排序后的异常区域列表
         */
        fun extractRegions(
            allIPEntries: List<SVMCodeInfoDecoder.IPEntry>,
            methodStartAddr: Long,
            methodEndAddr: Long
        ): List<ExceptionRegion> {
            // 过滤方法范围内有异常处理器的 IP
            val exceptionIPs = allIPEntries.filter { entry ->
                entry.absoluteAddress in methodStartAddr until methodEndAddr &&
                        entry.exceptionOffset != 0
            }.sortedBy { it.absoluteAddress }

            if (exceptionIPs.isEmpty()) return emptyList()

            Logger.DEBUG("Found ${exceptionIPs.size} IPs with exception handlers in range " +
                    "0x${methodStartAddr.toString(16)}-0x${methodEndAddr.toString(16)}")

            // 合并连续的、指向同一处理器的 IP 为异常区域
            val regions = mutableListOf<ExceptionRegion>()
            var regionStart = exceptionIPs[0].absoluteAddress
            var regionEnd = regionStart
            var currentHandler = exceptionIPs[0].absoluteAddress + exceptionIPs[0].exceptionOffset

            for (i in 1 until exceptionIPs.size) {
                val entry = exceptionIPs[i]
                val handler = entry.absoluteAddress + entry.exceptionOffset

                if (handler == currentHandler) {
                    // 同一处理器，扩展区域
                    regionEnd = entry.absoluteAddress
                } else {
                    // 不同处理器，关闭当前区域，开始新区域
                    regions.add(ExceptionRegion(regionStart, regionEnd, currentHandler))
                    regionStart = entry.absoluteAddress
                    regionEnd = regionStart
                    currentHandler = handler
                }
            }
            // 关闭最后一个区域
            regions.add(ExceptionRegion(regionStart, regionEnd, currentHandler))

            Logger.DEBUG("Merged into ${regions.size} exception regions")
            for (region in regions) {
                Logger.DEBUG("  try: 0x${region.tryStartAddr.toString(16)}-0x${region.tryEndAddr.toString(16)}" +
                        " -> handler: 0x${region.handlerAddr.toString(16)}")
            }

            return regions
        }
    }
}
