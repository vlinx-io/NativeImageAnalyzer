package io.vlinx.image.analyzer.ir1.analysis

/** Immutable image arguments at a String PrintStream call, including references
 * carried unchanged through loop copy SCCs. The caller proves the call contract. */
internal object NativeLiteralPrint {
    data class Arguments(val receiver: Long, val value: Long)
    private fun image(flow: NativeValueFlow, before: Long, register: String): Long? {
        val pointer = flow.pointer(before, NativeValueFlow.Location.Register(register)) ?: return null
        if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS) return null
        return (pointer.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject)?.offset
    }
    fun receiver(flow: NativeValueFlow, before: Long, classAt: (Long) -> String?): Long? =
        image(flow, before, "rdi")?.takeIf { classAt(it) == "java.io.PrintStream" }

    fun prove(flow: NativeValueFlow, before: Long, classAt: (Long) -> String?): Arguments? {
        val receiver = receiver(flow, before, classAt) ?: return null
        val value = image(flow, before, "rsi") ?: return null
        if (classAt(value) != "java.lang.String") return null
        return Arguments(receiver, value)
    }
}
