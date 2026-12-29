package io.vlinx.image.analyzer.ir0.insn

class BasicInsn(addr: Long, opcode: String, val opStr: String) : IR0Insn(addr, opcode) {
    override fun brief(): String {
        if (opcode == "ret") {
            return "return"
        }

        return "$opcode\t$opStr"
    }

    override fun toString(): String {
        return "0x${addr.toString(16)}\t${brief()}"
    }
}