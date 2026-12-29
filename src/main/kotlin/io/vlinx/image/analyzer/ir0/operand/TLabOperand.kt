package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.Aarch64CodeAnalyzer
import io.vlinx.image.analyzer.binfile.block.Block


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-22
 * @version 1.0.0
 */


class TLabOperand(opStr: String, block: Block) : Operand(opStr, block) {

    var location = ""

    init {
        // 前闭后开，取出[r15 + xx]中的r15 + xx
        this.location = opStr.replace(" ", "")

        if (block.method.analyzer is Amd64CodeAnalyzer) {
            when (this.location) {
                "r15+8" -> {
                    // 通常出现在"cmp rsp [r15 + 8]中
                    this.location = "tlab_rsp_ignore"
                }

                "r15+0x20" -> {
                    this.location = "tlab_end_ignore"
                }

                // tlab_top
                "r15+0x28" -> {
                    this.location = "tlab_${block.method.tlabSequence++}"
                }


                else -> {
                    this.location = "tlab_ignore"
                }
            }
        } else if (block.method.analyzer is Aarch64CodeAnalyzer) {
            // ARM64: x28 是 TLAB 寄存器
            when (this.location) {
                "x28+8", "x28+0x8" -> {
                    this.location = "tlab_rsp_ignore"
                }

                "x28+0x20" -> {
                    this.location = "tlab_end_ignore"
                }

                "x28+0x28" -> {
                    this.location = "tlab_${block.method.tlabSequence++}"
                }

                else -> {
                    this.location = "tlab_ignore"
                }
            }
        }
    }

    override fun toString(): String {
        return this.location
    }
}