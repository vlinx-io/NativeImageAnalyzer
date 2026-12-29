package io.vlinx.image.analyzer.ir1.variable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

open class Instance(override var type: String, override var name: String) : IInstance {

    override var parameter: Boolean = false
    override var newCreate: Boolean = false
    override var removable: Boolean = false


    override fun toString(): String {
        return this.name
    }


}