package io.vlinx.image.analyzer.ir0.insn

class ContinueInsn(addr: Long) : IR0Insn(addr, "continue") {

    override fun brief(): String {
        return this.opcode
    }


}