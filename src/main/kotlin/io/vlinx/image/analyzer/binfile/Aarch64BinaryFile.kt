package io.vlinx.image.analyzer.binfile

import capstone.Capstone
import io.vlinx.image.analyzer.ir0.analysis.Aarch64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.AnalysisOptions
import io.vlinx.image.analyzer.ir0.analysis.ICodeAnalyzer


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/7/25
 */

class Aarch64BinaryFile(filePath: String) : BinaryFile(filePath) {

    private val capstone = Capstone(Capstone.CS_ARCH_ARM64, Capstone.CS_MODE_ARM)

    override fun getArch(): String {
        return "aarch64"
    }


    override fun createCodeAnalyzer(options: AnalysisOptions, method: Method): ICodeAnalyzer {
        return Aarch64CodeAnalyzer(options, method)
    }

    override fun getCapstone(): Capstone {
        return capstone
    }
}