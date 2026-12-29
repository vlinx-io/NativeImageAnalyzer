package io.vlinx.image.analyzer.ir0.analysis.data


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

class StaticAsmOpExpression(private val items: List<Any?>) {

    var expr = ""

    init {
        for (item in items) {
            expr += item.toString()
        }
    }

    override fun toString(): String {
        return this.expr
    }

    override fun equals(other: Any?): Boolean {
        if (other !is StaticAsmOpExpression) {
            return false
        }

        return this.toString() == other.toString()
    }

}