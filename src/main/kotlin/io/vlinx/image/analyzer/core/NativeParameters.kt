package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeCallSlots
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** Share the already proved primitive ABI with the legacy emitter. No source
 * descriptor or unused receiver is reconstructed from a gap in the registers. */
internal object NativeParameters {
    fun locations(flow: NativeValueFlow, entries: Map<String, String>, frameSize: Long?,
                  abi: TargetAbi = TargetAbi.LINUX_AMD64): List<Pair<Loc, String>>? {
        if (entries.values.any { it !in setOf("int", "long", "float", "double") }) return null
        val outgoing = NativeCallSlots.arguments(flow, entries) ?: return null
        val result = ArrayList<Pair<Loc, String>>()
        for ((original, argument) in entries.entries.zip(outgoing.keys)) {
            val (entry, type) = original
            val memory = NativeValueFlow.memory(argument)
            val loc = if (memory == null) {
                val reg = NativeValueFlow.register(argument, flow.abi.isAarch64)?.name ?: return null
                val floating = type == "float" || type == "double"
                if (reg !in (if (floating) flow.abi.javaFpParams else flow.abi.javaIntParams)) return null
                Loc.Reg(reg)
            } else {
                val physical = NativeValueFlow.memory(entry) ?: return null
                val frame = frameSize ?: return null
                // JavaEmitter translates outgoing slots using CodeInfo's frame.
                // Require that to agree with the independent instruction proof.
                if (frame < 8 || frame % 8 != 0L || physical.offset != memory.offset + frame ||
                    memory.bytes != if (type == "int" || type == "float") 4 else 8) return null
                Loc.Slot(memory.offset)
            }
            result.add(loc to type)
        }
        if (result.map { it.first }.distinct().size != result.size) return null
        return result
    }
}
