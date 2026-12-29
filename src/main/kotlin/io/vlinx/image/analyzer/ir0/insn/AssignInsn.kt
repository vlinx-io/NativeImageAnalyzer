package io.vlinx.image.analyzer.ir0.insn

import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.ir0.variable.Variable
import io.vlinx.image.analyzer.util.InsnUtils


// 所有的数据流，最终都会体现在assign上
// 所有的控制流都会体现在if上

/*
 value可能的类型：
 1. Variable
 2. Expression
 3. InstanceInfo
 4. String/Number/RetValue
* */
class AssignInsn(addr: Long, var variable: Any, var value: Any?, val float: Boolean, val oriInsn: CsInsn?) :
    IR0Insn(addr, "assign") {

    var retAssign = false
    var retAddrSequence = 0

    init {
        if (variable.toString().contains("ignore") || value.toString().contains("ignore")) {
            this.removable = true
        }
    }

    override fun brief(): String {
        return "$variable = $value"
    }

    override fun toString(): String {
        return "${getAddrStr()}\t${brief()} <${oriInsn?.let { InsnUtils.insnToStr(oriInsn) }}, removable=${this.removable}>"
    }
}