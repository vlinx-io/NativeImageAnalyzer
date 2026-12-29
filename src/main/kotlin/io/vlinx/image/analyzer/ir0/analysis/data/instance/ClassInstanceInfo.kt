package io.vlinx.image.analyzer.ir0.analysis.data.instance

import io.vlinx.image.analyzer.constants.Constants


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-15
 * @version 1.0.0
 */

class ClassInstanceInfo(offset: Long, hubOffset: Long, var name: String) :
    InstanceInfo(offset, hubOffset, Constants.CLASS_CLASS_NAME) {

    var index = 0

    companion object {
        val instancesMap = HashMap<String, Int>()

        fun resetCounters() {
            instancesMap.clear()
        }
    }

    init {
        if (instancesMap[name] == null) {
            instancesMap[name] = 0
        }

        this.index = instancesMap[name]!! + 1
        instancesMap[name] = this.index
    }

    override fun toString(): String {
        return "Class{$name}_$index"
    }
}