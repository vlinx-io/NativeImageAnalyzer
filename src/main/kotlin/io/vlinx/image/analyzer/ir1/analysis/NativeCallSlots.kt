package io.vlinx.image.analyzer.ir1.analysis

/** Translate a proved emitted ABI from the callee's physical frame to the
 * caller's outgoing frame. The native call itself pushes one return address.
 * This does not infer a Java declaration order or an erased receiver.
 */
internal object NativeCallSlots {
    fun arguments(flow: NativeValueFlow, entries: Map<String, String>): Map<String, String>? {
        val frame = NativeStackFrame(flow)
        val arm64 = flow.abi.isAarch64
        val sp = flow.abi.stackPtrReg
        val minIncoming = flow.abi.incomingStackParamBase
        val returnAddrSize = flow.abi.incomingStackParamBase - flow.abi.defaultStackParamBase
        val result = linkedMapOf<String, String>()
        for ((operand, type) in entries) {
            val memory = NativeValueFlow.memory(operand, arm64)
            val location = if (memory == null) {
                NativeValueFlow.register(operand, arm64)?.name ?: return null
            } else {
                if (memory.base != sp || memory.index != null) return null
                val addresses = flow.instructions.values.flatMap { insn ->
                    insn.args.filter { NativeValueFlow.memory(it, arm64) == memory }
                        .map { frame.address(insn.address, it) }
                }.toSet()
                val incoming = addresses.singleOrNull() ?: return null
                if (incoming < minIncoming || incoming % 8 != 0L) return null
                if (arm64) "[sp, #${incoming - returnAddrSize}]"
                else "${if (memory.bytes == 4) "dword" else "qword"} ptr [rsp + ${incoming - returnAddrSize}]"
            }
            if (result.put(location, type) != null) return null
        }
        return result
    }

    fun expression(value: Any, type: String): String {
        val text = value.toString()
        return when (type) {
            "int" -> NativeValueFlow.number(text)?.toInt()?.toString() ?: text
            "float", "double" -> {
                val owner = if (type == "float") "Float" else "Double"
                when (text) {
                    "NaN" -> "$owner.NaN"
                    "Infinity" -> "$owner.POSITIVE_INFINITY"
                    "-Infinity" -> "$owner.NEGATIVE_INFINITY"
                    else -> if (type == "float") "(float) ($text)" else text
                }
            }
            "long" -> NativeValueFlow.number(text)?.let { "${it}L" } ?: "(long) ($text)"
            else -> text
        }
    }

    fun typedExpression(value: Any, type: String): Any {
        val rendered = expression(value, type)
        if (rendered == value.toString()) return value
        if (rendered.startsWith("($type) ("))
            return Expression(arrayListOf("($type) (", value, ")"))
        return Expression(arrayListOf(rendered))
    }
}
