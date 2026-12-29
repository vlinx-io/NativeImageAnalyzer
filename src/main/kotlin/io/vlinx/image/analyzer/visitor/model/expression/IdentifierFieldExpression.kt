package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

open class IdentifierFieldExpression(
    val value: IdentifierExpression,
    val offset: Any,
) : IdentifierExpression(value.identifier) {

    override fun toCode(): String {
        return "$value.f[$offset]"
    }
}