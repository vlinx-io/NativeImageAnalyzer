package io.vlinx.image.analyzer.ir0.analysis.data

import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

class ParamInfo(val location: String) : InstanceInfo(0, 0, "") {

    override fun toString(): String {
        return "param@[$location]"
    }

}