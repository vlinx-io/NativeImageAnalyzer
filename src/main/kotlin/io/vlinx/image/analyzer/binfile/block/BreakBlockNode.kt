package io.vlinx.image.analyzer.binfile.block


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-15
 * @version 1.0.0
 */

class BreakBlockNode(value: Block, val whileNode: WhileBlockNode) : BlockNode(value) {
}