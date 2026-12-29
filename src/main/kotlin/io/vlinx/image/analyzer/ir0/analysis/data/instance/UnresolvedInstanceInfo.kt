package io.vlinx.image.analyzer.ir0.analysis.data.instance

import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.util.InsnUtils
import io.vlinx.logging.Logger


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/25
 */

class UnresolvedInstanceInfo(val items: List<Any?>, insn: CsInsn) :
    InstanceInfo(0, 0, "") {

    init {
        Logger.ERROR("Create unresolved instance: $items, insn: ${InsnUtils.insnToStr(insn)}")
    }

    override fun toString(): String {
        return "unresolved@[$items]"
    }

}