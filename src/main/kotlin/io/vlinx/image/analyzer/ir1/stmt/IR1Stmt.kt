package io.vlinx.image.analyzer.ir1.stmt

import io.vlinx.image.analyzer.ir0.insn.IR0Insn


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-10
 * @version 1.0.0
 */

abstract class IR1Stmt(open val insn: IR0Insn) {
    var removable = false
    /** Whole-method value liveness proved this scalar write unread. */
    var deadValue = false

    abstract fun brief(): String
    abstract fun type(): String

    override fun toString(): String {
        if (type().isNotBlank()) {
            return "0x${insn.addr.toString(16)}\t<${type()}> ${brief()}"
        } else {
            return "0x${insn.addr.toString(16)}\t${brief()}"
        }
    }
}