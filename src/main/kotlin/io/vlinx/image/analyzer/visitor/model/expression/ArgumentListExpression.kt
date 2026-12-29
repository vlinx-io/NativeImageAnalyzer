package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class ArgumentListExpression(val args: List<Expression>) : Expression() {

    override fun toCode(): String {
        val builder = StringBuilder()

        builder.append("(")

        for (i in args.indices) {
            builder.append(args[i].toString())

            if (i < args.size - 1) {
                builder.append(", ")
            }
        }

        builder.append(")")

        return builder.toString()
    }
}