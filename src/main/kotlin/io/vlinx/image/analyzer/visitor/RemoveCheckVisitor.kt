package io.vlinx.image.analyzer.visitor

import io.vlinx.image.analyzer.parser.c.CBaseVisitor
import io.vlinx.image.analyzer.parser.c.CParser


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class RemoveCheckVisitor(val blockVisitor: BlockVisitor) : CBaseVisitor<Any?>() {

    var removable = false



    override fun visitJumpStatement(ctx: CParser.JumpStatementContext): Any? {

        if (ctx.Identifier() != null) {
            val label = ctx.Identifier().text
            val block = blockVisitor.labeledBlocks[label]
            if (block != null) {
                this.removable = block.removable
            }
        }


        return super.visitJumpStatement(ctx)
    }
}