package io.vlinx.image.analyzer.pseudo

import com.google.common.graph.MutableGraph
import com.google.common.graph.Traverser
import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.statement.GotoStatement
import io.vlinx.image.analyzer.visitor.model.statement.Statement
import org.antlr.v4.runtime.tree.ParseTree


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

open class CompoundBlock(visitor: BlockVisitor) : Block(visitor) {
    
    fun checkRemove() {

        for (item in cloneChildren()) {
            if (item is Statement) {
                if (item.removable) {
                    this.children.remove(item)
                }
                if (item is GotoStatement) {
                    val label = item.label
                    val block = visitor.labeledBlocks[label]
                    if (block == null || block.removable) {
                        item.removable = true
                        this.children.remove(item)
                    }
                }
            }
        }

        if (this.children.isEmpty()) {
            this.removable = true
        }

    }

}