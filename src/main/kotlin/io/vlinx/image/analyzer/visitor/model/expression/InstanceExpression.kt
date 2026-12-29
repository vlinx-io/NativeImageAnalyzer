package io.vlinx.image.analyzer.visitor.model.expression

import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

open class InstanceExpression(val value: InstanceInfo) : Expression() {

    override fun toCode(): String {
        return value.toString()
    }

}