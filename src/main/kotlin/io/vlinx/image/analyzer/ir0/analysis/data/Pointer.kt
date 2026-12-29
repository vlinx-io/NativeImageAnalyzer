package io.vlinx.image.analyzer.ir0.analysis.data

import io.vlinx.image.analyzer.binfile.block.Block


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/25
 */

class Pointer(location: Any, block: Block) : Container(location, block) {
    override fun toString(): String {
        return "ptr@[$location]"
    }
}