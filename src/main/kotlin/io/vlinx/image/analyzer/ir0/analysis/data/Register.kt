package io.vlinx.image.analyzer.ir0.analysis.data

import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.Aarch64CodeAnalyzer


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

class Register(location: String, block: Block) : Container(location, block) {

    init {
        this.location = toTopReg()
    }

    private fun toTopReg(): String {

        val location = this.location.toString()

        if (this.block.method.analyzer is Amd64CodeAnalyzer) {
            if (location.length == 2 && !location.startsWith("r")) {
                return "r" + location.replace("l", "x").replace("h", "x")
            } else if (location.length <= 4) {
                if (location.startsWith("e")) {
                    return "r" + location.removePrefix("e")
                } else if (location.endsWith("d") || location.endsWith("w") || location.endsWith("b")) {
                    return location.removeSuffix("d").removeSuffix("w").removeSuffix("b")
                }
            }

            if (location == "sil") {
                return "rsi"
            } else if (location == "dil") {
                return "rdi"
            } else if (location == "bpl" || location == "bp") {
                return "rbp"
            }
        } else if (this.block.method.analyzer is Aarch64CodeAnalyzer) {
            // ARM64: w0-w30 -> x0-x30
            if (location.startsWith("w") && location.length <= 3) {
                val num = location.removePrefix("w")
                if (num.all { it.isDigit() }) {
                    return "x$num"
                }
            }
            // s0-s31 -> d0-d31
            if (location.startsWith("s") && location.length <= 3) {
                val num = location.removePrefix("s")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
            // q0-q31 -> d0-d31
            if (location.startsWith("q") && location.length <= 3) {
                val num = location.removePrefix("q")
                if (num.all { it.isDigit() }) {
                    return "d$num"
                }
            }
        }

        return location
    }

    override fun toString(): String {
        return location.toString()
    }
}