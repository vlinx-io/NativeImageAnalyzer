package io.vlinx.image.analyzer.ir0.analysis.data

/** A proved allocation at its original effect position, not a runtime API call. */
class NativeArrayCreation(val descriptor: String, val length: Any) {
    init { require(descriptor.startsWith("[")) }
    val type: String get() = io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(descriptor)
    fun parts(value: Any): List<Any> {
        val rank = descriptor.takeWhile { it == '[' }.length
        val component = io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(descriptor.drop(rank))
        return listOf("new ", component, "[", value, "]", "[]".repeat(rank - 1))
    }
    override fun toString() = parts(length).joinToString("")
}
