package io.vlinx.image.analyzer.visitor.model.statement

import io.vlinx.image.analyzer.visitor.model.expression.Expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

class ReturnStatement(val expression: Expression?) : JumpStatement("return") {

    override fun toCode(): String {
        if (expression != null) {
            return "return $expression;"
        } else {
            return "return;"
        }
    }
}