package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry

/** Symbolic layout witness on the contiguous entry fallthrough path of a
 * runtime ABI method. This deliberately proves no merged program value and
 * must never be used to emit a user's control flow. Stops at calls/transfers.
 * Null/slow branches can leave this path; their values are not inferred. */
internal object RuntimeLayoutPath {
    sealed interface Atom {
        data class Register(val name: String): Atom
        data class Load(val address: Value, val bytes: Int): Atom
        data class Signed(val value: Value): Atom
    }
    data class Value(val terms: Map<Atom, Long>, val offset: Long = 0) {
        operator fun plus(other: Value): Value = Value((terms.keys + other.terms.keys).associateWith {
            (terms[it] ?: 0) + (other.terms[it] ?: 0)
        }.filterValues { it != 0L }, offset + other.offset)
        fun times(n: Long) = Value(terms.mapValues { it.value * n }.filterValues { it != 0L }, offset * n)
        fun load(bytes: Int) = Value(mapOf(Atom.Load(this, bytes) to 1L))
        fun singleLoad(bytes: Int): Atom.Load? = terms.entries.singleOrNull()?.takeIf {
            offset == 0L && it.value == 1L
        }?.key?.let { it as? Atom.Load }?.takeIf { it.bytes == bytes }
    }
    data class Store(val address: Value, val bytes: Int, val value: Value)
    data class Result(val registers: Map<String, Value>, val loads: Set<Atom.Load>, val stores: List<Store>,
                      val terminal: NativeValueFlow.Instruction)
    fun reg(name: String) = Value(mapOf(Atom.Register(name) to 1L))
    fun constant(value: Long) = Value(emptyMap(), value)

    fun read(instructions: Map<Long, NativeValueFlow.Instruction>): Result? {
        var at = instructions.keys.minOrNull() ?: return null
        val arm64 = instructions.values.firstOrNull()?.arm64 == true
        val registers = (if (arm64) (0..30).map { "x$it" } + "sp"
            else listOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"))
            .associateWith(::reg).toMutableMap()
        val loads = linkedSetOf<Atom.Load>()
        val stores = arrayListOf<Store>()
        fun address(m: NativeValueFlow.Memory): Value? {
            val base = registers[m.base] ?: return null
            val index = if (m.index == null) constant(0) else registers[m.index]?.times(m.scale.toLong()) ?: return null
            return base + index + constant(m.offset)
        }
        fun narrow(value: Value, bytes: Int?): Value? = when {
            bytes == 8 -> value
            bytes != 4 -> null
            value.terms.isEmpty() -> constant(value.offset and 0xffffffffL)
            value.singleLoad(4) != null -> value
            else -> null
        }
        fun operand(text: String, insn: NativeValueFlow.Instruction): Value? {
            if (arm64 && (text == "xzr" || text == "wzr")) return constant(0)
            NativeValueFlow.number(text)?.let { return constant(it) }
            NativeValueFlow.register(text, arm64)?.let { return registers[it.name]?.let { v -> narrow(v, NativeScalarEntry.width(text, arm64)) } }
            val m = if (arm64) NativeValueFlow.arm64Memory(insn, text) else NativeValueFlow.memory(text)
            if (m == null) return null
            val a = address(m) ?: return null
            if (m.bytes !in setOf(1, 2, 4, 8)) return null
            val l = Atom.Load(a, m.bytes); loads.add(l)
            return Value(mapOf(l to 1L))
        }
        repeat(512) {
            val i = instructions[at] ?: return null
            if (NativeValueFlow.isCall(i) || NativeValueFlow.isUnconditionalJump(i) ||
                i.op in setOf("ret", "retf", "ud2", "int3", "hlt", "brk", "udf"))
                return Result(registers.toMap(), loads, stores, i)
            // Only conditional direct branches may leave this layout path.
            if (NativeValueFlow.isConditionalBranch(i)) {
                if (NativeValueFlow.branchTarget(i) == null) return null
                at += i.size; return@repeat
            }
            val effects = i.writeEffects ?: return null
            if (arm64) {
                if (i.op == "ldp" && i.args.size >= 3) {
                    val r1 = NativeValueFlow.register(i.args[0], true)
                    val r2 = NativeValueFlow.register(i.args[1], true)
                    val elemW = NativeScalarEntry.width(i.args[0], true)
                    val isFrame = (r1?.name == "x29" && r2?.name == "x30") || i.args[2].contains("[sp")
                    val m = if (!isFrame) NativeValueFlow.arm64Memory(i, i.args[2]) else null
                    val a = m?.let(::address)
                    val v1 = if (a != null && elemW in setOf(4, 8)) {
                        val l1 = Atom.Load(a, elemW!!); loads.add(l1); Value(mapOf(l1 to 1L))
                    } else null
                    val v2 = if (a != null && elemW in setOf(4, 8)) {
                        val l2 = Atom.Load(a + constant(elemW!!.toLong()), elemW); loads.add(l2); Value(mapOf(l2 to 1L))
                    } else null
                    effects.writes.forEach { registers.remove(it) }
                    if (r1 != null && v1 != null) narrow(v1, elemW)?.let { registers[r1.name] = it }
                    if (r2 != null && v2 != null) narrow(v2, elemW)?.let { registers[r2.name] = it }
                    at += i.size
                    return@repeat
                }
                val dest = NativeValueFlow.register(i.args.firstOrNull().orEmpty(), true)
                val old = dest?.let { registers[it.name] }
                val value = when (i.op) {
                    "mov" -> if (i.args.size == 2) operand(i.args[1], i) else null
                    "movz" -> if (i.args.size in 2..3) {
                        val imm = NativeValueFlow.number(i.args[1])
                        val sh = i.args.getOrNull(2)?.trim()?.removePrefix("lsl ")?.trim()?.let(NativeValueFlow::number)?.toInt() ?: 0
                        imm?.let { constant((it and 0xffffL) shl sh) }
                    } else null
                    "movk" -> if (i.args.size in 2..3 && old != null && old.terms.isEmpty()) {
                        val imm = NativeValueFlow.number(i.args[1])
                        val sh = i.args.getOrNull(2)?.trim()?.removePrefix("lsl ")?.trim()?.let(NativeValueFlow::number)?.toInt() ?: 0
                        imm?.let {
                            val combined = (old.offset and (0xffffL shl sh).inv()) or ((it and 0xffffL) shl sh)
                            constant(combined)
                        }
                    } else null
                    "csel" -> if (i.args.size == 4) {
                        val cc = i.args[3].trim().lowercase()
                        when {
                            i.args[1] in setOf("xzr", "wzr") && cc == "eq" -> operand(i.args[2], i)
                            i.args[2] in setOf("xzr", "wzr") && cc == "ne" -> operand(i.args[1], i)
                            else -> null
                        }
                    } else null
                    "ldr", "ldur", "ldrb", "ldrh", "ldarb", "ldarh", "ldar" ->
                        if (i.args.size >= 2) operand(i.args.last(), i) else null
                    "ldrsw", "ldursw" ->
                        if (i.args.size >= 2) operand(i.args.last(), i)?.let { Value(mapOf(Atom.Signed(it) to 1L)) } else null
                    "sxtw" -> if (i.args.size == 2) operand(i.args[1], i)?.let { Value(mapOf(Atom.Signed(it) to 1L)) } else null
                    "add", "sub" -> if (i.args.size >= 3 && NativeScalarEntry.width(i.args[0], true) == 8) {
                        val base = operand(i.args[1], i)
                        val rhs = operand(i.args[2], i)
                        if (base != null && rhs != null) {
                            val shift = i.args.getOrNull(3)?.trim()
                            val scaledRhs = when {
                                shift == null -> rhs
                                shift.startsWith("lsl ") -> NativeValueFlow.number(shift.removePrefix("lsl ").trim())?.let { sh ->
                                    if (sh in 0..3) rhs.times(1L shl sh.toInt()) else null
                                }
                                else -> null
                            }
                            scaledRhs?.let { base + it.times(if (i.op == "add") 1 else -1) }
                        } else null
                    } else null
                    else -> null
                }
                if (i.op in setOf("str", "stur", "strb", "strh", "stlr", "stlrb", "stlrh") && i.args.size >= 2) {
                    val v = operand(i.args[0], i)
                    val m = NativeValueFlow.arm64Memory(i, i.args.last())
                    val a = m?.let(::address)
                    if (v != null && a != null && m.bytes in setOf(1, 2, 4, 8)) stores.add(Store(a, m.bytes, v))
                }
                effects.writes.forEach { registers.remove(it) }
                if (dest != null && value != null) narrow(value, NativeScalarEntry.width(i.args.first(), true))?.let { registers[dest.name] = it }
                at += i.size
                return@repeat
            }
            val dest = NativeValueFlow.register(i.args.first())
            val old = dest?.let { registers[it.name] }
            val value = when (i.op) {
                "mov", "movabs" -> operand(i.args.last(), i)
                "lea" -> NativeValueFlow.memory(i.args.last())?.let(::address)
                "movsxd" -> operand(i.args.last(), i)?.let { Value(mapOf(Atom.Signed(it) to 1L)) }
                "add", "sub" -> if (old == null || NativeScalarEntry.width(i.args.first()) != 8) null else
                    operand(i.args.last(), i)?.let { old + it.times(if (i.op == "add") 1 else -1) }
                else -> null
            }
            if (i.op == "mov" && dest == null && value != null) {
                val m = NativeValueFlow.memory(i.args.first())
                val a = m?.let(::address)
                if (a != null && m.bytes in setOf(1, 2, 4, 8)) stores.add(Store(a, m.bytes, value))
            }
            effects.writes.forEach { registers.remove(it) }
            if (dest != null && value != null) narrow(value, NativeScalarEntry.width(i.args.first()))?.let { registers[dest.name] = it }
            at += i.size
        }
        return null
    }
}
