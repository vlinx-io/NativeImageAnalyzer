package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class PrefixSelfExpression(private val operator: String, val expression: Expression) : Expression() {
    override fun toCode(): String {
        return "$operator$expression"
    }
}