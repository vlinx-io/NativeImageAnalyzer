package io.vlinx.image.analyzer.binfile

import capstone.Capstone
import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.AnalysisOptions
import io.vlinx.image.analyzer.ir0.analysis.ICodeAnalyzer


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-12
 * @version 1.0.0
 */

class Amd64BinaryFile(filePath: String) : BinaryFile(filePath) {

    private val capstone = Capstone(Capstone.CS_ARCH_X86, Capstone.CS_MODE_64)


    override fun getArch(): String {
        return "amd64"
    }

    private fun shouldSkip(insn: CsInsn, prevInsn: CsInsn): Boolean {
        if (Amd64CodeAnalyzer.JMP_MNEMONICS.contains(insn.mnemonic) && prevInsn.opStr.contains(Amd64CodeAnalyzer.TLAB_REGISGER)) {
            return true
        }
        return false
    }

    
    override fun createCodeAnalyzer(options: AnalysisOptions, method: Method): ICodeAnalyzer {
        val analyzer = Amd64CodeAnalyzer(options, method)
        if (this.binType == Constants.BinType.PE) {
            analyzer.regFloatParamsSize = 4
            analyzer.paramRegisters.clear()
            analyzer.paramRegisters.addAll(
                listOf(
                    "rdx",
                    "r8",
                    "r9",
                    "rdi",
                    "rsi",
                    "rcx",
                    "xmm0",
                    "xmm1",
                    "xmm2",
                    "xmm3",
                )
            )
        }
        return analyzer
    }

    override fun getCapstone(): Capstone {
        return capstone
    }

}