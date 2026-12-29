package io.vlinx.image.analyzer.pseudo

import com.google.common.graph.MutableGraph
import com.google.common.graph.Traverser
import io.vlinx.image.analyzer.visitor.BlockVisitor
import java.lang.StringBuilder


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class LabeledBlock(val label: String, visitor: BlockVisitor) : Block(visitor) {

    override fun toCode(): String {
        val builder = StringBuilder()
        if (removable) {
            builder.append("/* ---  removable  ---- */\n")
        }

        builder.append("$label:\n")
        builder.append(super.toCode())
        return builder.toString()
    }

}