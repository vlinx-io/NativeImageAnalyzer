package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

class ConditionalExpression(
    private val expr0: Expression,
    private val expr1: Expression,
    private val expr2: Expression
) : Expression() {

    override fun toCode(): String {
        return "($expr0 ? $expr1 : $expr2})"
    }

}