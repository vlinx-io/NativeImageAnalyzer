package io.vlinx.image.analyzer.ir0.analysis.data.instance

import io.vlinx.image.analyzer.util.StringUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-20
 * @version 1.0.0
 */

class StringInstanceInfo(offset: Long, hubOffset: Long, className: String, val value: String) :
    InstanceInfo(offset, hubOffset, className) {

    override fun toString(): String {
        return """"${StringUtils.unEscapeString(value)}""""
    }

}