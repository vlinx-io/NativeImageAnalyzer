package io.vlinx.image.analyzer.ir1.variable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */

class UnresolvedVariable(override var type: String, override var name: String) : IVariable {

    override var removable: Boolean = false


    override fun toString(): String {
        return name
    }
}