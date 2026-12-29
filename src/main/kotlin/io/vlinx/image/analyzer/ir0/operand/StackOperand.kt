package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.ir0.analysis.Expression
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.util.NumberUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-23
 * @version 1.0.0
 */

class StackOperand(opStr: String, block: Block) : Operand(opStr, block) {

    var locationInStmt = ""
    var indexInStmt = ""
    var index = ""

    init {
        val expression = Expression(opStr)
        this.locationInStmt = expression.calc(block, false).toString()
        this.locationInStmt =
            "sp" + this.locationInStmt.removePrefix(block.method.analyzer.stackRegister).replace(" ", "")
                .replace("+", "_")
        this.indexInStmt = this.locationInStmt.removePrefix("sp_")

        try {
            this.indexInStmt = "0x" + NumberUtils.toLong(this.indexInStmt).toString(16)
        } catch (t: Throwable) {
            // ignore
        }

        this.locationInStmt = "sp_${this.indexInStmt}"
    }

    override fun toString(): String {
        return this.locationInStmt
    }
}