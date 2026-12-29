package io.vlinx.image.analyzer.ir1.analysis

/** A complete, constant int vector passed by stack address to a multi-array allocation.
 * Only a single straight-line lifetime is accepted; unknown stores and escapes fail closed.
 */
internal object NativeArrayDimensions {
    /** A frame-local vector may be filled from saved entry integers and its
     * address may move between full-width registers before the allocation. */
    fun expressions(flow: NativeValueFlow, call: Long, rank: Int,
                    resolve: (Long, String) -> String?): List<String>? {
        if (rank !in 1..255) return null
        val frame = NativeStackFrame(flow)
        val base = frame.address(call, "[rdx]") ?: return null
        var at = call
        var register = "rdx"
        val seen = hashSetOf<Pair<Long, String>>()
        var start: Long
        while (true) {
            if (!seen.add(at to register)) return null
            val def = flow.reaching(at, NativeValueFlow.Location.Register(register)).singleOrNull()
                ?.let(flow.instructions::get) ?: return null
            if (def.args.firstOrNull() != register) return null
            if (def.op == "lea") {
                if (frame.address(def.address, def.args.last()) != base) return null
                start = def.address
                break
            }
            if (def.op != "mov" || def.args.last() != NativeValueFlow.register(def.args.last())?.name) return null
            at = def.address
            register = def.args.last()
        }
        val values = arrayOfNulls<String>(rank)
        var previous = start
        at = start + flow.instructions.getValue(start).size
        while (at != call) {
            val insn = flow.instructions[at] ?: return null
            if (flow.predecessors[at] != setOf(previous)) return null
            if (insn.op != "nop") {
                if (insn.op !in setOf("mov", "movabs") || insn.args.size != 2) return null
                val memory = NativeValueFlow.memory(insn.args[0])
                if (memory != null) {
                    val address = frame.address(at, insn.args[0]) ?: return null
                    val offset = address - base
                    val bytes = memory.bytes
                    if (offset < rank * 4L && offset + bytes > 0) {
                        if (offset < 0 || offset % 4 != 0L || bytes != 4 || offset / 4 >= rank) return null
                        values[(offset / 4).toInt()] = resolve(at, insn.args[1]) ?: return null
                    }
                    // Do not permit a vector address to escape through a store.
                    if (NativeValueFlow.register(insn.args[1]) != null &&
                        frame.address(at, "[${insn.args[1]}]") == base) return null
                } else {
                    val target = NativeValueFlow.register(insn.args[0]) ?: return null
                    if (target.name == "rsp") return null
                    if (frame.address(at, "[${insn.args[1]}]") == base && insn.args[0] != target.name) return null
                }
            }
            previous = at
            at += insn.size
        }
        if (flow.predecessors[call] != setOf(previous) || values.any { it == null }) return null
        // RDX is the only Java argument that may carry the vector address.
        if (listOf("rdi", "rsi", "rcx", "r8", "r9").any { frame.address(call, "[$it]") == base }) return null
        return values.map { it!! }
    }

    /** Expand allocations used as arrays; retain the existing opaque-object rendering
     * when only object identity is consumed. Header reads alone are not element uses.
     */
    fun hasElementAccess(flow: NativeValueFlow, call: Long): Boolean =
        flow.instructions.values.any { insn ->
            insn.op != "lea" && insn.args.any operandLoop@ { operand ->
                val memory = NativeValueFlow.memory(operand) ?: return@operandLoop false
                if (memory.offset < 8) return@operandLoop false
                val pointer = flow.pointer(insn.address, NativeValueFlow.Location.Register(memory.base))
                    ?: return@operandLoop false
                pointer.encoding == NativeValueFlow.Encoding.ADDRESS &&
                    pointer.origins.singleOrNull().let { it is NativeValueFlow.Origin.Call && it.address == call }
            }
        }

    fun prove(flow: NativeValueFlow, call: Long, rank: Int): List<Int>? {
        if (rank !in 1..255) return null
        val pointer = NativeValueFlow.Location.Register("rdx")
        val start = flow.reaching(call, pointer).singleOrNull() ?: return null
        val definition = flow.instructions[start] ?: return null
        if (definition.op != "lea" || definition.args.size != 2 || definition.args[0] != "rdx") return null
        val base = NativeValueFlow.memory(definition.args[1]) ?: return null
        if (base.base != "rsp" || base.index != null) return null
        val values = arrayOfNulls<Int>(rank)
        var previous = start
        var address = start + definition.size
        while (address != call) {
            val insn = flow.instructions[address] ?: return null
            if (flow.predecessors[address] != setOf(previous)) return null
            if (insn.op == "nop") {
                previous = address
                address += insn.size
                continue
            }
            if (insn.op !in setOf("mov", "movabs") || insn.args.size != 2) return null
            val memory = NativeValueFlow.memory(insn.args[0])
            if (memory != null) {
                if (memory.index != null || memory.base !in setOf("rdx", "rsp")) return null
                val offset = memory.offset - if (memory.base == "rsp") base.offset else 0L
                if (offset < 0 || offset % 4 != 0L || offset / 4 >= rank || memory.bytes != 4) return null
                val value = NativeValueFlow.number(insn.args[1]) ?: return null
                if (value !in Int.MIN_VALUE.toLong()..0xffffffffL) return null
                values[(offset / 4).toInt()] = value.toInt()
            } else {
                val target = NativeValueFlow.register(insn.args[0]) ?: return null
                if (target.name in setOf("rsp", "rdx")) return null
                // No pointer escape through another register or memory read.
                if (NativeValueFlow.number(insn.args[1]) == null) return null
            }
            previous = address
            address += insn.size
        }
        if (flow.predecessors[call] != setOf(previous) || values.any { it == null }) return null
        return values.map { it!! }
    }
}
