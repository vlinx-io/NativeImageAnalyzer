package io.vlinx.image.analyzer.pseudo

import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.expression.Expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class SwitchBlock(condition: Expression, visitor: BlockVisitor) : ConditionBlock(condition, visitor) {

    val cases = mutableListOf<CaseBlock>()

    override fun doBlockRemove() {
        super.doBlockRemove()

        for (case in cases) {
            case.doBlockRemove()
        }
    }

    override fun collectGotoTargets() {
        super.collectGotoTargets()
        for (case in cases) {
            case.collectGotoTargets()
        }
    }

    override fun optimizeGoto() {
        super.optimizeGoto()
        for (case in cases) {
            case.optimizeGoto()
        }
    }
}