package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class ConstantExpression(val constant: String) : Expression() {
    override fun toCode(): String {
        return constant
    }
}