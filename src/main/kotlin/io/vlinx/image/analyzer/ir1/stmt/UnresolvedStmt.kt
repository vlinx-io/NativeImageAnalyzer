package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.IR0Insn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class UnresolvedStmt(val str: String, override val insn: IR0Insn) : IR1Stmt(insn) {
    private var rewrittenBrief: String? = null

    override fun brief(): String {
        return rewrittenBrief ?: str
    }

    fun rewriteBrief(newStr: String) {
        rewrittenBrief = newStr
    }

    override fun type(): String {
        return "unresolved"
    }
}