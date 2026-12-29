package io.vlinx.image.analyzer.ir1.analysis
internal object NativeSignedIntExtension {
    fun prove(flow:NativeValueFlow,at:Long,operand:String):Boolean {
        if(NativeScalarEntry.width(operand)!=8)return false
        val roots=NativeScalarFlow(flow).wordDefinitions(at,operand)?:return false
        return roots.isNotEmpty() && roots.all { def ->
            val i=flow.instructions[def.address]
            i!=null && i.op=="movsxd" && NativeScalarEntry.width(i.args[0])==8 &&
                (NativeScalarEntry.width(i.args[1])?:NativeValueFlow.memory(i.args[1])?.bytes)==4
        }
    }
}
