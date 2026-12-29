package io.vlinx.image.analyzer.ir0.analysis.data

import io.vlinx.image.analyzer.binfile.block.Block


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

open class Container(var location: Any, val block: Block) {

    override fun equals(other: Any?): Boolean {
        if (other !is Container) {
            return false
        }

        return this.toString() == other.toString()
    }

    override fun hashCode(): Int {
        return this.toString().hashCode()
    }

}