package io.vlinx.image.analyzer.ir0.insn

class JmpInsn(addr: Long, target: Long) : JccInsn(addr, "jmp", target) {

    init {
        this.removable = true
    }

}