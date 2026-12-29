package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.util.NumberUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

class ImmOperand(opStr: String, block: Block) : Operand(opStr, block) {

    override fun toString(): String {
        return this.opStr
    }

    fun getValue(float: Boolean): Any {
        if (float) {
            try {
                return java.lang.Double.parseDouble(opStr)
            } catch (t: Throwable) {
                throw Exception("Can't parse immediate number :$opStr")
            }

        } else {
            try {
                return NumberUtils.toLong(opStr)
            } catch (t: Throwable) {
                throw Exception("Can't parse immediate number :$opStr")
            }
        }
    }

}