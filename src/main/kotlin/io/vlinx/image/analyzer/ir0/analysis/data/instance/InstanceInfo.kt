package io.vlinx.image.analyzer.ir0.analysis.data.instance

import java.io.Serializable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-12
 * @version 1.0.0
 */

open class InstanceInfo(val offset: Long, var hubOffset: Long, var className: String) : Serializable {

    override fun toString(): String {
        return "${className}@0x${offset.toString(16)}"
    }
}