package io.vlinx.image.analyzer.ir0.insn

open class JccInsn(addr: Long, opcode: String, val target: Long) : IR0Insn(addr, opcode) {
    override fun brief(): String {
        return "${this.opcode} 0x${target.toString(16)}"
    }

    override fun toString(): String {
        return "${getAddrStr()}\t${brief()}"
    }
}