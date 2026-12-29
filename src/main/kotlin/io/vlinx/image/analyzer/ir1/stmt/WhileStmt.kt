package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir0.insn.WhileInsn
import io.vlinx.image.analyzer.ir1.analysis.Expression


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class WhileStmt(override val condition: Expression, override val insn: WhileInsn) : IfStmt(condition, insn) {

    override fun brief(): String {
        return "while($condition)"
    }

}