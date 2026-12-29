package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir0.insn.RetInsn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class ReturnStmt(override val insn: RetInsn) : IR1Stmt(insn) {
    override fun brief(): String {
        return insn.brief()
    }

    override fun type(): String {
        return ""
    }
}
