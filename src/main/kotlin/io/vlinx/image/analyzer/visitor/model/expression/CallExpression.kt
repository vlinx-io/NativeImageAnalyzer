package io.vlinx.image.analyzer.visitor.model.expression

import io.vlinx.image.analyzer.visitor.MethodInfo


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class CallExpression(
    private var funcName: String,
    private var arguments: ArgumentListExpression,
    var retType: String,
    val methodInfo: MethodInfo?
) :
    Expression() {

    override fun toCode(): String {
        val builder = StringBuilder()
        builder.append(funcName)
        builder.append(arguments.toString())

        if (methodInfo != null) {
            builder.append("<distance=${methodInfo.distance}, lookupTime=${methodInfo.lookupTime}>")
        }

        return builder.toString()
    }

}