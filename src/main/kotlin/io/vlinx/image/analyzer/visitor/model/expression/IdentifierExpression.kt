package io.vlinx.image.analyzer.visitor.model.expression

import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.Aarch64CodeAnalyzer


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

open class IdentifierExpression(var identifier: String) : Expression() {

    init {
        // 在这里实现寄存器的转换
        this.identifier = toTopReg(identifier)
    }

    private fun toTopReg(identifier: String): String {
        // AMD64 寄存器转换
        if (Amd64CodeAnalyzer.DATA_REGISTERS.contains(identifier)) {
            if (identifier.length == 2 && !identifier.startsWith("r")) {
                return "r" + identifier.replace("l", "x").replace("h", "x")
            } else if (identifier.length <= 4) {
                if (identifier.startsWith("e")) {
                    return "r" + identifier.removePrefix("e")
                } else if (identifier.endsWith("d") || identifier.endsWith("w") || identifier.endsWith("b")) {
                    return identifier.removeSuffix("d").removeSuffix("w").removeSuffix("b")
                }
            }

            return when (identifier) {
                "sil" -> "rsi"
                "dil" -> "rdi"
                "bpl", "bp" -> "rbp"
                else -> identifier
            }
        }

        // AArch64 寄存器转换
        if (Aarch64CodeAnalyzer.DATA_REGISTERS.contains(identifier)) {
            // w0-w30 -> x0-x30
            if (identifier.startsWith("w") && identifier.length <= 3) {
                val num = identifier.removePrefix("w")
                if (num.all { it.isDigit() }) {
                    return "x$num"
                }
            }
            // s0-s31 -> d0-d31
            if (identifier.startsWith("s") && identifier.length <= 3) {
                val num = identifier.removePrefix("s")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
            // q0-q31 -> d0-d31
            if (identifier.startsWith("q") && identifier.length <= 3) {
                val num = identifier.removePrefix("q")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
        }

        return identifier
    }

    override fun toCode(): String {
        return this.identifier
    }
}