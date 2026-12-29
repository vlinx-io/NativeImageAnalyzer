package io.vlinx.image.analyzer.visitor.model.statement


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

open class JumpStatement(val jumpWord: String) : Statement() {
    override fun toCode(): String {
        return "$jumpWord;"
    }
}