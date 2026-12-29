package io.vlinx.image.analyzer.pseudo

import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.statement.GotoStatement
import io.vlinx.image.analyzer.visitor.model.statement.Statement
import java.lang.StringBuilder
import java.util.HashMap


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/3
 */

open class Block(val visitor: BlockVisitor) {
    val inputs = LinkedHashSet<Block>()
    var removable = false
    val parents = LinkedHashSet<Block>()
    val children = mutableListOf<Any?>()
    var varTable = HashMap<String, Any?>()

    open fun toCode(): String {
        val builder = StringBuilder()

        for (item in children) {
            when (item) {
                is Block -> {
                    builder.append("${item.toCode()}\n")
                }

                else -> {
                    builder.append("$item\n")
                }
            }
        }

        return builder.toString()
    }

    fun addStatement(stmt: Statement) {
        this.children.add(stmt)
    }

    fun addBlock(block: Block) {
        this.children.add(block)
        block.parents.add(this)
    }

    protected fun tab(code: String): String {
        val builder = StringBuilder()
        for (line in code.lines()) {
            builder.append("\t$line\n")
        }
        return builder.toString()
    }

    protected open fun selfRemove() {
        if (this.removable) {
            for (parent in parents) {
                parent.children.remove(this)
            }
        }
    }

    open fun doBlockRemove() {
        selfRemove()

        for (item in cloneChildren()) {
            if (item is Block) {
                item.doBlockRemove()
            } else if (item is Statement) {
                if (item.removable) {
                    this.children.remove(item)
                }
            }
        }
    }

    fun cloneChildren(): MutableList<Any?> {
        val list = mutableListOf<Any?>()
        list.addAll(this.children)
        return list
    }

    open fun collectGotoTargets() {
        for (item in this.children) {
            if (item is GotoStatement) {
                visitor.gotoTargets.add(item.label)
            }
            if (item is Block) {
                item.collectGotoTargets()
            }
        }
    }

    open fun optimizeGoto() {
        val children = cloneChildren()
        var index = -1
        var gotoTarget = ""

        // 先寻找goto语句
        for (i in children.indices) {
            val item = children[i]
            if (item is GotoStatement) {
                index = i
                gotoTarget = item.label
                visitor.gotoTargets.add(gotoTarget)
                break
            }
            if (item is Block) {
                if (item.children.isNotEmpty() && item.children.last() is GotoStatement) {
                    index = i
                    val gotoStmt = item.children.last() as GotoStatement
                    val target = gotoStmt.label
                    visitor.gotoTargets.add(target)
                    break
                }
            }
        }


        //有找到goto语句
        if (index != -1) {

            if (index < children.size - 1) {
                // goto语句之前的元素
                for (i in 0..index) {
                    val item = children[i]
                    if (item is Block) {
                        item.optimizeGoto()
                    }
                }

                val removedItems = mutableListOf<Any?>()
                for (i in index + 1 until children.size) {
                    val item = children[i]
                    // 遇到需要保留的block，remove结束
                    if (item is LabeledBlock) {
                        if (visitor.gotoTargets.contains(item.label)) {
                            break
                        }
                    }
                    this.children.remove(item)
                    removedItems.add(item)
                }

                if (removedItems.isNotEmpty() && removedItems.first() is LabeledBlock) {
                    val labeledBlock = removedItems.first() as LabeledBlock
                    visitor.removedBlocks[labeledBlock.label] = removedItems
                }
            }

            // 如果goto的目标是一个已经移除的label
            if (visitor.removedBlocks.containsKey(gotoTarget)) {
                this.children.addAll(index, visitor.removedBlocks[gotoTarget]!!)
            }

        }
        // 没找到goto语句
        else {
            for (item in children) {
                if (item is Block) {
                    item.optimizeGoto()
                }
            }
        }
    }


}