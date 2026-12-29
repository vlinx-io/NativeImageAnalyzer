package io.vlinx.image.analyzer.pseudo

import com.google.common.graph.MutableGraph
import io.vlinx.image.analyzer.visitor.BlockVisitor
import io.vlinx.image.analyzer.visitor.model.expression.Expression
import org.antlr.v4.runtime.tree.ParseTree


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class ForBlock(condition: Expression, visitor: BlockVisitor) : ConditionBlock(condition, visitor) {
    val loopBlock = LoopBlock(visitor)
}