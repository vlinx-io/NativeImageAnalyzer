package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class UnaryExpression(private val operator: String, private val expression: Expression) : Expression() {
    override fun toCode(): String {
        return "$operator$expression"
    }

}