package io.vlinx.image.analyzer.ir1.analysis

/** Skip only control transfers and stack stores whose value already agrees
 * with the replacement path. The first other operation remains observable. */
internal class NativeEquivalentExit(private val flow: NativeValueFlow, private val replacement: Long) {
    fun destination(start: Long): Long? {
        var at = start; val seen = HashSet<Long>()
        while (seen.add(at)) {
            val i = flow.instructions[at] ?: return null
            at = when {
                i.op == "nop" -> i.address + i.size
                i.op == "jmp" -> NativeValueFlow.number(i.args.first()) ?: return null
                i.op == "mov" && NativeValueFlow.stack(i.args.first()) != null -> {
                    val source = NativeValueFlow.register(i.args.last()) ?: return null
                    val value = flow.pointer(i.address, source) ?: return null
                    if (value != flow.pointer(replacement, NativeValueFlow.stack(i.args.first())!!)) return null
                    i.address + i.size
                }
                else -> return at
            }
        }
        return null
    }
}
