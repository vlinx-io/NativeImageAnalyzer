package io.vlinx.image.analyzer.visitor.model.statement


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/12
 */

class GotoStatement(val label: String) : JumpStatement("goto") {

    override fun toCode(): String {
        return "goto $label;"
    }
}