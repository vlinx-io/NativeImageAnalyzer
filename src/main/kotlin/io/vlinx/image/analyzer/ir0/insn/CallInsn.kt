package io.vlinx.image.analyzer.ir0.insn

import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.variable.Parameter
import io.vlinx.image.analyzer.ir0.variable.RetValue

class CallInsn(addr: Long, val target: Long, val paramMap: LinkedHashMap<Parameter, Any?>, val retSequence: Int) :
    IR0Insn(addr, "call") {

    var targetMethodName = ""
    var targetInstance: InstanceInfo? = null
    var distance: Double = 0.0
    var lookupTime: Int = 0
    var static: Boolean = false
    var explicitNativeArguments: Boolean = false
    var multiArrayDimensions: List<Any>? = null

    var retValue: RetValue

    init {
        this.retValue = RetValue(retSequence)
    }

    override fun brief(): String {
        val arguments = ArrayList<Any?>()
        paramMap.keys.forEach { arguments.add(paramMap[it]) }

        val methodName = getMethodName()
        var str = "${methodName.split("(")[0]}(${arguments?.joinToString(", ")})"
        if (retValue.type.isNotBlank() && retValue.type != "void") {
            str = "$retValue = $str"
        }
        return str
    }

    /** Native ABI corroborates a receiver-only public instance invocation. */
    var nativeReceiverOnly: Boolean = false

    override fun toString(): String {
        return "${getAddrStr()}\t${brief()} <addr=0x${target.toString(16)}, static=$static, distance=$distance, lookupTime=$lookupTime>"
    }

    fun getMethodName(): String {
        var methodName = ""

        if (this.targetMethodName.isNotBlank()) {
            methodName = this.targetMethodName
        } else {
            methodName = "sub_0x${this.target.toString(16)}"
        }
        return methodName
    }
}
