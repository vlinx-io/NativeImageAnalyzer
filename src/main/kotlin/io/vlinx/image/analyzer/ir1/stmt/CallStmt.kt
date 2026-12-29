package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.variable.RetValue
import io.vlinx.image.analyzer.ir1.variable.IVariable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

class CallStmt(
    val methodName: String,
    /**
     * 实参表。
     *
     * 之所以可变：代码生成有两条读实参的路 —— 一条读 [brief]，另一条直接读这张表
     * （sboutlining 的拼接表达式走的就是这条）。寄存器活跃区间拆分改名时两边都要改，
     * 只改 brief 的话，输出里会留下一个没人声明过的旧寄存器名。
     */
    val arguments: MutableList<Any?>,
    val retValue: RetValue,
    override val insn: CallInsn
) : IR1Stmt(insn) {

    private var stmtStr = ""

    init {
        var str = "${methodName.split("(")[0]}(${arguments?.joinToString(", ")})"

        if (insn.nativeReceiverOnly && arguments.size == 1) {
            str = "(${arguments.single()}).${methodName.substringBefore('(').substringAfterLast('.')}()"
        }

        // TODO fix next time
        if (str.startsWith("java.util.logging.Logger.getLogger")) {
            str = str.replace("java.util.logging.Logger.getLogger","java.lang.StringConcatHelper.prepend")
            retValue.type = "long"
        }

        if (insn.distance >= 0.08) {
            str = "?$str"
        }

        if (retValue.type.isNotBlank() && retValue.type != "void") {
            str = "$retValue = $str"
        }


        stmtStr = str
    }


    override fun brief(): String {
        return stmtStr
    }

    /**
     * 重写调用表达式 (用于代码生成阶段的语义优化)
     */
    fun rewriteBrief(newStr: String) {
        stmtStr = newStr
    }

    override fun type(): String {

        if (retValue.type.isBlank()) {
            return "unknown"
        }

        return retValue.type
    }

}
