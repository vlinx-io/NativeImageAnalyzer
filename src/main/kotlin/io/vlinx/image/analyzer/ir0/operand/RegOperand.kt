package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.Aarch64CodeAnalyzer
import io.vlinx.image.analyzer.binfile.block.Block


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

open class RegOperand(opStr: String, block: Block) : Operand(opStr, block) {

    var topReg = ""

    init {
        if (!this.block.method.analyzer.dataRegisters.contains(opStr)) {
            throw Exception("Invalid RegOperand: $opStr")
        }
        this.topReg = toTopReg()
    }

    // 把低位寄存器全部都靠到高位寄存器
    private fun toTopReg(): String {
        if (this.block.method.analyzer is Amd64CodeAnalyzer) {
            if (this.opStr.length == 2 && !this.opStr.startsWith("r")) {
                return "r" + this.opStr.replace("l", "x").replace("h", "x")
            } else if (this.opStr.length <= 4) {
                if (this.opStr.startsWith("e")) {
                    return "r" + this.opStr.removePrefix("e")
                } else if (this.opStr.endsWith("d") || this.opStr.endsWith("w") || this.opStr.endsWith("b")) {
                    return this.opStr.removeSuffix("d").removeSuffix("w").removeSuffix("b")
                }
            }

            if (this.opStr == "sil") {
                return "rsi"
            } else if (this.opStr == "dil") {
                return "rdi"
            } else if (this.opStr == "bpl" || this.opStr == "bp") {
                return "rbp"
            }
        } else if (this.block.method.analyzer is Aarch64CodeAnalyzer) {
            // ARM64: w0-w30 -> x0-x30 (32位到64位)
            if (this.opStr.startsWith("w") && this.opStr.length <= 3) {
                val num = this.opStr.removePrefix("w")
                if (num.all { it.isDigit() }) {
                    return "x$num"
                }
            }
            // s0-s31 -> d0-d31 (单精度到双精度)
            if (this.opStr.startsWith("s") && this.opStr.length <= 3) {
                val num = this.opStr.removePrefix("s")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
            // q0-q31 -> d0-d31 (128位到64位, 取低64位)
            if (this.opStr.startsWith("q") && this.opStr.length <= 3) {
                val num = this.opStr.removePrefix("q")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
        }

        return this.opStr
    }

    override fun toString(): String {
        return this.topReg
    }
}