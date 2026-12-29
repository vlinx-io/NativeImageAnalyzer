package io.vlinx.image.analyzer.pseudo

import com.google.common.graph.MutableGraph
import io.vlinx.image.analyzer.visitor.BlockVisitor


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class LoopBlock(visitor: BlockVisitor) : CompoundBlock(visitor) {
}