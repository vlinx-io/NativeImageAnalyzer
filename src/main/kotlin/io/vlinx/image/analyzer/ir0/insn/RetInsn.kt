package io.vlinx.image.analyzer.ir0.insn

class RetInsn(addr: Long, opcode: String, val opStr: String) : IR0Insn(addr, opcode) {
    var value: Any? = null
    override fun brief(): String {
        return value?.let { "return $it" } ?: "return"
    }

    override fun toString(): String {
        return "0x${addr.toString(16)}\t${brief()}"
    }
}
