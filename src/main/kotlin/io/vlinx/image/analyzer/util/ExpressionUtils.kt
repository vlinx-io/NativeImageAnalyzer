package io.vlinx.image.analyzer.util

import io.vlinx.image.analyzer.visitor.model.expression.Expression
import io.vlinx.image.analyzer.visitor.model.expression.ParenExpression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/13
 */

object ExpressionUtils {

    fun removeParen(expression: Expression): Expression {
        if (expression !is ParenExpression) {
            return expression
        }

        val expr = expression.expression
        if (expr is ParenExpression) {
            return removeParen(expr)
        }
        return expr
    }

}