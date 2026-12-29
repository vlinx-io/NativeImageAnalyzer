package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

class AssignmentExpression(private val left: Expression, private val right: Expression, private val operator: String) :
    Expression() {

    override fun toCode(): String {

        return "$left $operator $right"

    }
}