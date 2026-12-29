package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

abstract class Expression {

    var removable = false

    override fun hashCode(): Int {
        return this.toString().hashCode()
    }

    override fun equals(other: Any?): Boolean {
        if (other == null) {
            return false
        }

        if (other.javaClass != this.javaClass) {
            return false
        }

        return this.toString() == other.toString()
    }

    protected abstract fun toCode(): String

    override fun toString(): String {
        return this.toCode()
    }

}