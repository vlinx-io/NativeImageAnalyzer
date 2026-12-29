package io.vlinx.image.analyzer.visitor.model.statement


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

abstract class Statement {

    var removable = false

    protected abstract fun toCode(): String

    override fun toString(): String {
        return this.toCode() + " <Removable=$removable>"

    }
}