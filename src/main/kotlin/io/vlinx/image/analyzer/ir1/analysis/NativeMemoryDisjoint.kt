package io.vlinx.image.analyzer.ir1.analysis

import java.math.BigInteger

/** Proves that an address calculation cannot overlap a particular object's bytes. */
internal class NativeMemoryDisjoint(private val flow: NativeValueFlow) {
    private fun definition(before: Long, register: String): NativeValueFlow.Instruction? =
        flow.reaching(before, NativeValueFlow.Location.Register(register)).singleOrNull()?.let { flow.instructions[it] }

    fun excludes(before: Long, memory: NativeValueFlow.Memory, pointer: NativeValueFlow.Pointer, size: Long): Boolean {
        if (memory.bytes <= 0 || size <= 0) return false
        val base = NativeValueFlow.Location.Register(memory.base)
        if (memory.index == null && flow.pointer(before, base) == pointer) {
            return memory.offset <= -memory.bytes || memory.offset >= size
        }
        if (memory.index == null || memory.scale != 1 || memory.bytes != 1) return false
        // base = P & -C; index = (P - (base + S)) >>> k; address = base + index + H.
        // With x = P mod C, address-P = H + ((x-S) mod 2^64 >>> k) - x.
        val mask = definition(before, memory.base) ?: return false
        if (mask.args[0] != memory.base) return false
        if (mask.op != "and" || flow.pointer(mask.address, base) != pointer) return false
        val bits = NativeValueFlow.number(mask.args.last()) ?: return false
        if (bits >= 0 || bits == Long.MIN_VALUE) return false
        val chunk = -bits
        if (chunk and (chunk - 1) != 0L) return false
        val shift = definition(before, memory.index) ?: return false
        if (shift.args[0] != memory.index) return false
        if (shift.op != "shr") return false
        val count = NativeValueFlow.number(shift.args.last())?.toInt()?.takeIf { it in 1..63 } ?: return false
        val sub = definition(shift.address, memory.index) ?: return false
        if (sub.args[0] != memory.index) return false
        if (sub.op != "sub" || flow.pointer(sub.address, NativeValueFlow.Location.Register(memory.index)) != pointer) return false
        val startReg = NativeValueFlow.register(sub.args.last()) ?: return false
        if (sub.args.last() != startReg.name) return false
        val start = definition(sub.address, startReg.name) ?: return false
        if (start.args[0] != startReg.name) return false
        if (start.op != "lea") return false
        val startAddress = NativeValueFlow.memory(start.args.last()) ?: return false
        if (startAddress.index != null || definition(start.address, startAddress.base)?.address != mask.address) return false
        val s = startAddress.offset
        val h = memory.offset
        if (h < 0 || s <= h || s >= chunk) return false
        // x>=S: H+((x-S)>>>k)-x <= H-S < 0; its magnitude is less than C.
        // x<S: unsigned underflow gives a large positive displacement. Bound its minimum.
        val minUnderflow = BigInteger.ONE.shiftLeft(64).subtract(BigInteger.valueOf(s)).shiftRight(count)
            .add(BigInteger.valueOf(h)).subtract(BigInteger.valueOf(s - 1))
        return minUnderflow >= BigInteger.valueOf(size)
    }
}
