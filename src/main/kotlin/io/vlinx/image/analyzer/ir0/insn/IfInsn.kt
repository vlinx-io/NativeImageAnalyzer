package io.vlinx.image.analyzer.ir0.insn

import io.vlinx.image.analyzer.ir0.variable.Variable
import io.vlinx.image.analyzer.util.InsnUtils

// 所有的数据流，最终都会体现在assign上
// 所有的控制流都会体现在if上

// if满足条件去右侧，即跳转侧，不满足条件去左侧

open class IfInsn(
    addr: Long,
    var leftStmt: Any?,
    var rightStmt: Any?,
    var leftValue: Any?,
    var rightValue: Any?,
    var target: Long,
    var symbol: String,
    val cmpInsn: CmpInsn?
) :
    IR0Insn(addr, "if") {

    init {
        checkRemovable()
    }

    override fun brief(): String {
        return "${this.opcode} ($leftStmt $symbol $rightStmt)"
    }

    override fun toString(): String {
        return "0x${addr.toString(16)}\t${brief()} <${
            cmpInsn?.let {
                InsnUtils.insnToStr(
                    cmpInsn!!.oriInsn!!
                )
            }
        }, goto 0x${target.toString(16)}, removable=$removable>"
    }

    private fun checkRemovable() {

        if (leftStmt is Variable && leftStmt.toString().contains("ignore")) {
            this.removable = true
            return
        }

        if (rightStmt is Variable && rightStmt.toString().contains("ignore")) {
            this.removable = true
            return
        }


        // 关于数组判定与初始化的分支
        // TODO 验证准确性
        if (leftValue.toString().contains("0x17") && leftValue.toString().contains("&") && leftValue.toString()
                .contains("0xfffffffffffffff8")
        ) {
            this.removable = true
            return
        }

        // TODO 更准确的判断
        if (symbol == "==" && this.rightValue == "0x80000000") {
            this.removable = true
            return
        }



    }

    fun toWhileInsn(): WhileInsn {
        val whileInsn = WhileInsn(
            this.addr,
            this.leftStmt,
            this.rightStmt,
            this.leftValue,
            this.rightValue,
            this.target,
            this.symbol,
            this.cmpInsn
        )

        return whileInsn
    }
}