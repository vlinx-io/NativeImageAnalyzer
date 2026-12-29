package io.vlinx.image.analyzer.ir0.insn

import capstone.Capstone

open class CmpInsn(
    addr: Long,
    opcode: String,
    val leftStmt: Any?,
    val rightStmt: Any?,
    val leftValue: Any?,
    val rightValue: Any?,
    val oriInsn: Capstone.CsInsn?
) :
    IR0Insn(addr, opcode) {
    override fun brief(): String {
        return "${this.opcode} $leftStmt, $rightStmt"
    }

    override fun toString(): String {
        return "${getAddrStr()}\t${brief()}"
    }
}