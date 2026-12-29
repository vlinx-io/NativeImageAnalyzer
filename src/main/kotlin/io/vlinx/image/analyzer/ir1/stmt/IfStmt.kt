package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir1.analysis.Expression


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

open class IfStmt(open val condition: Expression, override val insn: IfInsn) : IR1Stmt(insn) {

    var removeThen = false
    /** else 分支是 SVM 的运行时检查路径，只输出 then。与 removeThen 对称。 */
    var removeElse = false
    override fun brief(): String {
        return "if($condition)"
    }

    override fun type(): String {
        return ""
    }

}