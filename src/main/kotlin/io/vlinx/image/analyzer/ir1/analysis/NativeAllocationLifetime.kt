package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Origin

/** After a Graal Java call, only stack spills can retain these nonescaping allocations.
 * Track the old spills forward: a static allocation site can run again on a loop backedge.
 * The caller must separately prove that the object did not escape before the call and that
 * the called API does not retain or return it. Java calls clobber all allocatable registers.
 */
internal class NativeAllocationLifetime(private val graph: NativeValueFlow,
    private val callStackReads: (Long) -> Set<Location.Stack>? = { null }) {
    private val stores = setOf("mov", "movq", "movd", "movsd", "movss", "vmovsd", "vmovss")

    private fun overlaps(a: Location.Stack, b: Location.Stack) =
        a.offset < b.offset + b.bytes && b.offset < a.offset + a.bytes

    /** May-dependence deliberately retains mixed/unknown paths, unlike pointer identity. */
    private fun mayCarry(before: Long, slot: Location.Stack, origins: Set<Origin>): Boolean {
        val todo = ArrayDeque<Pair<Long, Location>>()
        val seen = HashSet<Pair<Long, Location>>()
        todo.add(before to slot)
        while (todo.isNotEmpty()) {
            val item = todo.removeLast()
            if (!seen.add(item)) continue
            for (address in graph.reaching(item.first, item.second)) {
                val insn = graph.instructions[address] ?: continue
                if (origins.any { origin -> when (origin) {
                    is Origin.ThreadLocalLoad -> origin.address == address
                    is Origin.Call -> origin.address == address && item.second == Location.Register("rax")
                    else -> false
                } }) return true
                if (insn.op == "call") continue
                InsnWriteEffects.of(insn.mnemonic, insn.operands, false)?.reads.orEmpty().forEach {
                    todo.add(address to Location.Register(it))
                }
                val overwritten = insn.args.firstOrNull()?.let(NativeValueFlow::stack)
                val oldSlot = item.second as? Location.Stack
                if (oldSlot != null && overwritten != null &&
                    (overwritten.offset > oldSlot.offset || overwritten.offset + overwritten.bytes < oldSlot.offset + oldSlot.bytes)) {
                    todo.add(address to oldSlot)
                }
                for ((index, operand) in insn.args.withIndex()) {
                    val writeOnly = index == 0 && (insn.op in stores || insn.op == "lea" || insn.op.startsWith("movz") || insn.op.startsWith("movs"))
                    val reg = NativeValueFlow.register(operand)
                    if (reg != null && !writeOnly) todo.add(address to reg)
                    val mem = NativeValueFlow.memory(operand) ?: continue
                    todo.add(address to Location.Register(mem.base))
                    mem.index?.let { todo.add(address to Location.Register(it)) }
                    if (!writeOnly && insn.op != "lea") NativeValueFlow.stack(operand)?.let { todo.add(address to it) }
                }
            }
        }
        return false
    }

    fun noPayloadRead(births: Set<Long>, call: Long, pointer: NativeValueFlow.Pointer): Boolean {
        for (address in graph.region(births, call)) {
            if (address == call) continue
            val insn = graph.instructions.getValue(address)
            if (insn.op == "nop") continue
            for ((index, operand) in insn.args.withIndex()) {
                val mem = NativeValueFlow.memory(operand) ?: continue
                if (index == 0 && insn.op in stores) continue
                if (insn.op == "lea" || insn.op.startsWith("prefetch")) continue
                val base = graph.pointer(address, Location.Register(mem.base))
                if (base != null && base.origins.any { it in pointer.origins } &&
                    (mem.index != null || mem.bytes == 0 || mem.offset + mem.bytes > 4)) return false
            }
        }
        return true
    }

    fun noReadAfter(call: Long, origins: Set<Origin>): Boolean {
        val slots = graph.instructions.values.flatMap { it.args }.mapNotNull(NativeValueFlow::stack).toSet()
        val initial = slots.filterTo(HashSet()) { mayCarry(call, it, origins) }
        val todo = ArrayDeque<Pair<Long, Set<Location.Stack>>>()
        graph.successors[call].orEmpty().forEach { todo.add(it to initial) }
        val seen = HashMap<Long, Set<Location.Stack>>()
        var steps = 0
        while (todo.isNotEmpty()) {
            if (++steps > 10000) return false
            val (address, incoming) = todo.removeLast()
            if (incoming.isEmpty()) continue
            val previous = seen[address]
            if (previous != null && previous.containsAll(incoming)) continue
            val live = (previous.orEmpty() + incoming).toMutableSet()
            seen[address] = live.toSet()
            val insn = graph.instructions.getValue(address)
            if (insn.op == "ret") continue
            if (insn.op == "call") {
                val target = insn.args.firstOrNull()?.let(NativeValueFlow::number) ?: return false
                val reads = callStackReads(target) ?: return false
                if (reads.any { read -> live.any { overlaps(it, read) } }) return false
            }
            if (insn.op == "lea" && insn.args.any { NativeValueFlow.memory(it)?.base == "rsp" }) return false
            if (insn.op == "mov" && insn.args.getOrNull(1) == "rsp") return false
            for ((index, operand) in insn.args.withIndex()) {
                val slot = NativeValueFlow.stack(operand) ?: continue
                if (insn.op == "lea" || insn.op.startsWith("prefetch")) continue
                if (index == 0 && insn.op in stores) continue
                if (live.any { overlaps(it, slot) }) return false
            }
            val destination = insn.args.firstOrNull()?.let(NativeValueFlow::stack)
            if (destination != null && insn.op in stores) live.removeAll {
                destination.offset <= it.offset && destination.offset + destination.bytes >= it.offset + it.bytes
            }
            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return false
            val stackChange = when {
                insn.op == "pop" -> {
                    if (live.any { overlaps(it, Location.Stack(0, 8)) }) return false
                    8L
                }
                insn.op == "push" -> -8L
                insn.op in setOf("add", "sub") && insn.args.firstOrNull() == "rsp" -> {
                    val amount = insn.args.getOrNull(1)?.let(NativeValueFlow::number) ?: return false
                    if (insn.op == "add") amount else -amount
                }
                "rsp" in effects.writes || insn.op in setOf("pushfq", "popfq", "enter", "leave") -> return false
                else -> 0L
            }
            val after = if (stackChange == 0L) live else live.mapNotNullTo(HashSet()) {
                if (stackChange > 0 && it.offset + it.bytes <= stackChange) null
                else it.copy(offset = it.offset - stackChange)
            }
            graph.successors[address].orEmpty().forEach { todo.add(it to after) }
        }
        return true
    }
    companion object {
        /** Native stack arguments are above the callee's return address. Follow frame changes
         * on the callee CFG; never infer its stack inputs from an incomplete Java signature. */
        fun callerStackReads(body: NativeValueFlow,
            exceptionExit: (Long) -> Boolean = { false },
            tailReads: (Long) -> Set<Location.Stack>? = { null }): Set<Location.Stack>? {
            val todo = ArrayDeque<Pair<Long, Map<String, Long>>>()
            todo.add(body.instructions.keys.minOrNull()!! to mapOf("rsp" to 0L))
            val seen = HashSet<Pair<Long, Map<String, Long>>>()
            val reads = HashSet<Location.Stack>()
            while (todo.isNotEmpty()) {
                if (seen.size > 10000) return null
                val item = todo.removeLast()
                if (!seen.add(item)) continue
                val (address, aliases) = item
                val offset = aliases.getValue("rsp")
                val insn = body.instructions.getValue(address)
                if (insn.op in setOf("ret", "ud2", "int3", "hlt")) continue
                if (insn.op == "call" && insn.args.firstOrNull()?.let(NativeValueFlow::number)?.let(exceptionExit) == true) continue
                val effect = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
                val target = insn.args.firstOrNull()?.let(NativeValueFlow::register)?.name
                val source = insn.args.getOrNull(1)?.let(NativeValueFlow::register)?.name
                val memory = insn.args.getOrNull(1)?.let(NativeValueFlow::memory)
                val move = insn.op == "mov"
                val lea = insn.op == "lea"
                val adjust = insn.op in setOf("add", "sub") && target in aliases
                val copy = (move && source in aliases) || (lea && memory?.base in aliases)
                if (copy && (target == null || insn.args.first() != target)) return null
                if (adjust && insn.args.first() != target) return null
                val replacement = when {
                    move && source in aliases -> aliases.getValue(source!!)
                    lea && memory?.base in aliases -> {
                        if (memory!!.index != null) return null
                        aliases.getValue(memory.base) + memory.offset
                    }
                    adjust -> {
                        val amount = insn.args.getOrNull(1)?.let(NativeValueFlow::number) ?: return null
                        aliases.getValue(target!!) + if (insn.op == "add") amount else -amount
                    }
                    else -> null
                }
                for ((index, operand) in insn.args.withIndex()) {
                    val mem = NativeValueFlow.memory(operand)
                    if (mem != null) {
                        if (mem.index in aliases) return null
                        val base = aliases[mem.base] ?: continue
                        if (mem.index != null) return null
                        if (lea) continue
                        if (index == 0 && insn.op in setOf("mov", "movq", "movd", "movsd", "movss", "vmovsd", "vmovss",
                                "movdqu", "movdqa", "movups", "movaps", "movupd", "movapd",
                                "vmovdqu", "vmovdqa", "vmovups", "vmovaps", "vmovupd", "vmovapd")) continue
                        if (insn.op.startsWith("prefetch")) continue
                        if (mem.bytes == 0) return null
                        val start = base + mem.offset - 8
                        if (start + mem.bytes > 0) reads.add(Location.Stack(start, mem.bytes))
                    } else {
                        val reg = NativeValueFlow.register(operand)?.name ?: continue
                        if (reg !in aliases) continue
                        val overwritten = index == 0 && reg in effect.writes && !adjust
                        if (!overwritten && !(copy || adjust || insn.op in setOf("cmp", "test"))) return null
                    }
                }
                if (insn.op == "call" && aliases.keys.any { it in setOf("rdi", "rsi", "rdx", "rcx", "r8", "r9") }) return null
                if (insn.op == "pop" && offset >= 8) reads.add(Location.Stack(offset - 8, 8))
                val after = aliases.toMutableMap()
                if (insn.op == "call") after.keys.retainAll(setOf("rsp"))
                else effect.writes.forEach { after.remove(it) }
                if (target != null && replacement != null) after[target] = replacement
                when (insn.op) {
                    "push" -> after["rsp"] = offset - 8
                    "pop" -> after["rsp"] = offset + 8
                    "pushfq", "popfq", "enter", "leave" -> return null
                }
                if ("rsp" !in after) return null
                if (insn.op.startsWith("j")) {
                    val destination = insn.args.firstOrNull()?.let(NativeValueFlow::number) ?: return null
                    if (destination !in body.instructions) {
                        if (after.getValue("rsp") > 0) return null
                        val external = tailReads(destination) ?: return null
                        for (read in external) {
                            val translated = read.copy(offset = read.offset + after.getValue("rsp"))
                            if (translated.offset + translated.bytes > 0) reads.add(translated)
                        }
                    }
                }
                if (insn.op != "jmp" && address + insn.size !in body.instructions) return null
                body.successors[address].orEmpty().forEach { todo.add(it to after.toMap()) }
            }
            return reads
        }
    }
}
