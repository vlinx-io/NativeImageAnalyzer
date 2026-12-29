package io.vlinx.image.analyzer.util

import capstone.Capstone


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-10-19
 * @version 1.0.0
 */

object InsnUtils {

    fun insnToStr(insn: Capstone.CsInsn, withAddr: Boolean = true): String {
        var str = "${insn.mnemonic} ${insn.opStr}"
        if (withAddr) {
            str = "0x${insn.address.toString(16)} $str"
        }

        return str
    }
}