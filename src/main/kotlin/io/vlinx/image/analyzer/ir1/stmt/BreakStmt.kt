package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.BreakInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class BreakStmt(override val insn: BreakInsn) : IR1Stmt(insn) {
    override fun brief(): String {
        return "break"
    }

    override fun type(): String {
        return ""
    }


}