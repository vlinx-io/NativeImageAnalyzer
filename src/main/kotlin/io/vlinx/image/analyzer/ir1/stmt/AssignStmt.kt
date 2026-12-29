package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir1.variable.IVariable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

class AssignStmt(variable: IVariable, value: Any?, val newCreate: Boolean, override val insn: AssignInsn) :
    IR1Stmt(insn) {

    /**
     * 赋值目标与值。
     *
     * 之所以可变: 寄存器活跃区间拆分(见 RegisterLiveRangeSplitter)会在 IR1 生成之后
     * 把语句里的寄存器名换成版本名。代码生成只按文本读这两个字段，改写不会丢结构信息。
     */
    var variable: IVariable = variable
    var value: Any? = value

    init {
        if (variable.removable) this.removable = true
    }

    override fun brief(): String {
        return "$variable = $value"
    }

    override fun type(): String {
        if (variable.type.isBlank()) {
            return "unknown"
        }

        return variable.type
    }
    
}