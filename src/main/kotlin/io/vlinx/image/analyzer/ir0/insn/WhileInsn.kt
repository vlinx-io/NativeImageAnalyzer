package io.vlinx.image.analyzer.ir0.insn

class WhileInsn(
    addr: Long,
    leftStmt: Any?,
    rightStmt: Any?,
    leftValue: Any?,
    rightValue: Any?,
    target: Long,
    symbol: String,
    cmpInsn: CmpInsn?
) : IfInsn(addr, leftStmt, rightStmt, leftValue, rightValue, target, symbol, cmpInsn) {

    override fun brief(): String {
        return "while ($leftStmt $symbol $rightStmt)"
    }
}