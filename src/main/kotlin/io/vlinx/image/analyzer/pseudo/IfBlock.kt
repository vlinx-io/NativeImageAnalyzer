package io.vlinx.image.analyzer.pseudo

import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.expression.Expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class IfBlock(
    condition: Expression, val thenBlock: ThenBlock, var elseBlock: ElseBlock?,
    visitor: BlockVisitor
) : ConditionBlock(condition, visitor) {

    init {
        thenBlock.varTable.putAll(this.varTable)
        elseBlock?.varTable?.putAll(this.varTable)
    }

    override fun toCode(): String {

        var code = "if(${(this.condition)}){\n${thenBlock.toCode().prependIndent("\t").trimEnd()}\n}"

        if (this.elseBlock != null) {
            code += "else{\n${elseBlock!!.toCode().prependIndent("\t").trimEnd()}\n}"
        }

        if (this.removable) {
            code = "/* ---  removable  ---- */\n$code"
        }

        return code

    }

    private fun checkRemove() {
        this.thenBlock.checkRemove()
        this.elseBlock?.checkRemove()
    }

    override fun selfRemove() {
        this.checkRemove()
        if (this.removable) {
            super.selfRemove()
            return
        }

        if (elseBlock != null && elseBlock!!.removable) {
            this.elseBlock == null
        }
        if (thenBlock.removable) {
            // 用else代替自身
            if (this.elseBlock != null && !elseBlock!!.removable) {
                for (parent in parents) {
                    val index = parent.children.indexOf(this)
                    parent.children[index] = elseBlock
                }
            }
            // 或者整体移除
            else {
                for (parent in parents) {
                    parent.children.remove(this)
                }
            }
        }
    }


    override fun doBlockRemove() {
        selfRemove()

        if (!thenBlock.removable) {
            for (item in thenBlock.cloneChildren()) {
                if (item is Block) {
                    item.doBlockRemove()
                }
            }
        }

        if (elseBlock != null && !elseBlock!!.removable) {
            for (item in elseBlock!!.cloneChildren()) {
                if (item is Block) {
                    item.doBlockRemove()
                }
            }
        }

        if (elseBlock != null && elseBlock!!.children.isEmpty()) {
            this.elseBlock!!.removable = true
        }

        if (thenBlock.children.isEmpty()) {
            this.thenBlock.removable = true
        }

        selfRemove()
    }

    override fun collectGotoTargets() {
        super.collectGotoTargets()
        this.thenBlock.collectGotoTargets()
        this.elseBlock?.collectGotoTargets()
    }

    override fun optimizeGoto() {
        super.optimizeGoto()
        this.thenBlock.optimizeGoto()
        this.elseBlock?.optimizeGoto()
    }
}