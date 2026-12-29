package io.vlinx.image.analyzer.pseudo

import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.expression.Expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class DoWhileBlock(condition: Expression, visitor: BlockVisitor) : ConditionBlock(condition, visitor) {
    val loopBlock = LoopBlock(visitor)

    override fun toCode(): String {
        return "do{\n${loopBlock.toCode().prependIndent("\t").trimEnd()}\n}while(${condition})"
    }


    override fun doBlockRemove() {
        super.doBlockRemove()
        this.loopBlock.doBlockRemove()
    }

    override fun collectGotoTargets() {
        super.collectGotoTargets()
        this.loopBlock.collectGotoTargets()
    }

    override fun optimizeGoto() {
        super.optimizeGoto()
        this.loopBlock.optimizeGoto()
    }
}