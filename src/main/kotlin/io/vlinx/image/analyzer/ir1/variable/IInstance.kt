package io.vlinx.image.analyzer.ir1.variable


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-05
 * @version 1.0.0
 */

interface IInstance : IVariable {

    var parameter: Boolean
    var newCreate: Boolean

}