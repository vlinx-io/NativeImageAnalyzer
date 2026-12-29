package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.binfile.block.Block


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

// value: Operand对应的opStr，来自于capstone的反编译结果
open abstract class Operand(val opStr: String, val block: Block) {

    override fun equals(other: Any?): Boolean {
        if (other is Operand) {
            return this.opStr == other.opStr
        }

        return false
    }

    override fun hashCode(): Int {
        return this.opStr.hashCode()
    }

    override fun toString(): String {
        return this.opStr
    }
}