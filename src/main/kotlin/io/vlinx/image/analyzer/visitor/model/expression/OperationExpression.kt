package io.vlinx.image.analyzer.visitor.model.expression

import io.vlinx.image.analyzer.exception.AnalyzerException


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

open class OperationExpression(val expressions: List<Expression>, val operators: List<String>) : Expression() {


    override fun toCode(): String {

        if (operators.size != expressions.size - 1) {
            throw AnalyzerException("Invalid operation expressions")
        }

        val builder = StringBuilder()
        for (i in expressions.indices) {
            builder.append(expressions[i].toString())

            if (i < operators.size) {
                builder.append(operators[i])
            }
        }

        return builder.toString()
    }
}