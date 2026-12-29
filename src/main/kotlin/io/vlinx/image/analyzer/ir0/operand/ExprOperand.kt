package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.ir0.analysis.Expression
import io.vlinx.image.analyzer.binfile.block.Block

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-21
 * @version 1.0.0
 */

class ExprOperand(opStr: String, block: Block) :
    Operand(opStr, block) {

    /*
    ExprOperand有且只有一种形式[reg1 + reg2? + imm]
     */

    var value: Any?

    init {
        val _opStr = opStr.removePrefix("${block.method.analyzer.biasRegister} + ")
            .removePrefix("${block.method.analyzer.biasRegister}+")
        this.value = Expression(_opStr).calc(block, false)
    }

    override fun toString(): String {
        return this.value.toString()
    }


    // TODO 应该要在这里放calc，因为ExprOperand中的元素简单且可控


}