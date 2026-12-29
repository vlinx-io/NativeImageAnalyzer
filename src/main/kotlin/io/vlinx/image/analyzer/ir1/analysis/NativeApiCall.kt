package io.vlinx.image.analyzer.ir1.analysis

/** A proved public call replacing its native implementation region. Operand
 * values are captured at entry; the continuation is after the native result. */
internal data class NativeApiCall(val name: String, val returnType: String,
    val operands: List<String>, val continuation: Long, val booleanArguments: Set<Int> = emptySet(),
    val arrayDescriptor: String? = null, val resultBindings: List<ResultBinding>? = null) {
    var constantOperands: Map<Int,Any> = emptyMap()
    var registerOperands: Set<Int> = emptySet()
    var intUpdates: Map<String,Int> = emptyMap()
    data class ResultBinding(val operand: String, val arrayLength: Boolean = false)
}
