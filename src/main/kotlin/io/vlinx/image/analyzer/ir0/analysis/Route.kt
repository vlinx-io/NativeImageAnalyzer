package io.vlinx.image.analyzer.ir0.analysis

import io.vlinx.image.analyzer.binfile.block.BlockNode

/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-14
 * @version 1.0.0
 */

class Route(list: List<BlockNode>) {

    val path = ArrayList<BlockNode>()
    val removeMap = HashMap<Long, Boolean>()

    init {
        path.addAll(list)
    }


    override fun hashCode(): Int {
        return this.toString().hashCode()
    }

    override fun toString(): String {
        return this.path.toString()
    }

    override fun equals(other: Any?): Boolean {
        return this.toString() == other.toString()
    }
}