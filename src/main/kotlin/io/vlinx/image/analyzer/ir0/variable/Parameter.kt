package io.vlinx.image.analyzer.ir0.variable

import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.ir0.operand.Operand
import io.vlinx.image.analyzer.ir0.operand.RegOperand


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-19
 * @version 1.0.0
 */

class Parameter(val location: Operand, val block: Block) {

    var type = ""

    override fun equals(other: Any?): Boolean {
        if (other is Parameter) {
            return other.toString() == this.toString()
        }

        return false
    }

    // HashSet是使用hashCode来判断是否相同的
    override fun hashCode(): Int {
        return this.toString().hashCode()
    }

    override fun toString(): String {
        return if (location is RegOperand) {
            "param@$location"
        } else {
            "param@[$location]"
        }
    }

    fun toVariable(): Variable {
        return block.createVariable(this.location)
    }
}