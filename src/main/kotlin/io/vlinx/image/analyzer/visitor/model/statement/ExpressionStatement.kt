package io.vlinx.image.analyzer.visitor.model.statement

import io.vlinx.image.analyzer.visitor.model.expression.Expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

class ExpressionStatement(val expression: Expression) : Statement() {
    override fun toCode(): String {
        return "$expression;"
    }
}