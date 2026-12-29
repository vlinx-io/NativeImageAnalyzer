package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.ContinueInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class ContinueStmt(override val insn: ContinueInsn) : IR1Stmt(insn) {
    override fun brief(): String {
        return "continue"
    }

    override fun type(): String {
        return ""
    }


}