package io.vlinx.image.analyzer.ir0.variable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-09-22
 * @version 1.0.0
 */

class RetValue(val sequence: Int) {

    var type = ""
    var arrayDescriptor: String? = null

    override fun toString(): String {
        // 表示的是返回值本身，或者返回对象的内存地址
        return "ret_$sequence"
    }
}
