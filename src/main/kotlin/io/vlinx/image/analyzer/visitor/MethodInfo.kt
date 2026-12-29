package io.vlinx.image.analyzer.visitor


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/10
 */

class MethodInfo(
    val clazz: String,
    val name: String,
    val retType: String,
    val static: Boolean,
    val params: List<String>,
    val distance: Double,
    val lookupTime: Double
) {

}