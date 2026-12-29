package io.vlinx.image.analyzer.ir0.analysis.data.instance


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/25
 */

// 所有可以有field的东西都是InstanceInfo的襳
class ParamInstanceInfo(val location: String) : InstanceInfo(0, 0, "") {

    override fun toString(): String {
        return "param@[$location]"
    }

}