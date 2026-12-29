package io.vlinx.image.analyzer.binfile.block


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-16
 * @version 1.0.0
 */

class LatchBlockNode(value: Block, val whileNode: WhileBlockNode) : BlockNode(value) {
}