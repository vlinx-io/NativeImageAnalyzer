package io.vlinx.image.analyzer.ir0.insn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-15
 * @version 1.0.0
 */

open abstract class IR0Insn(val addr: Long, val opcode: String) {
    var expansionIndex: Int = 0

    var removable = false
        set(value) {
            field = field or value
        }

    fun getAddrStr(): String {
        return "0x${addr.toString(16)}"
    }

    abstract fun brief(): String

    override fun toString(): String {
        return "0x${addr.toString(16)}\t${brief()}"
    }


}
