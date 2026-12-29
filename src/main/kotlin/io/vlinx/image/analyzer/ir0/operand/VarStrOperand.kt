package io.vlinx.image.analyzer.ir0.operand

import io.vlinx.image.analyzer.binfile.block.Block


// 针对一些String肯定可以转换为Variable，直接生成VarStrOperand，就不需要再经过Operand的分析
class VarStrOperand(varStr: String, block: Block) : Operand(varStr, block) {
    override fun toString(): String {
        return this.opStr
    }
}