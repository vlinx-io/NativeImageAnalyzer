package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class StringExpression(val str: String) : Expression() {

    override fun toCode(): String {
        return str
    }
}
