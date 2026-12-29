package io.vlinx.image.analyzer.ir1.analysis

/** A small, conservative native heap interpreter for nonescaping constant objects.
 * Unknown calls invalidate live allocations. Values merge only when every incoming
 * path agrees, except distinct allocation identities retain their own fields.
 */
internal class NativeConstantHeap(
    private val flow: NativeValueFlow,
    private val hubClass: (Long) -> String?,
    private val callName: (Long) -> String?,
    private val freshAligned: (NativeValueFlow.Pointer, Long) -> Boolean = { _, _ -> false }
) {
    private data class Address(val site: Long, val offset: Long = 0)
    private sealed interface Value {
        data class Number(val bits: Long) : Value
        data class References(val addresses: Set<Address>, val encoding: NativeValueFlow.Encoding = NativeValueFlow.Encoding.ADDRESS) : Value
        data class Image(val offset: Long, val encoding: NativeValueFlow.Encoding = NativeValueFlow.Encoding.ADDRESS) : Value
        data class Header(val type: String) : Value
    }
    private data class Stored(val value: Value, val bytes: Int)
    private data class State(
        val registers: Map<String, Value> = emptyMap(),
        val stack: Map<Long, Stored> = emptyMap(),
        val objects: Map<Long, Map<Long, Stored>> = emptyMap(),
        val coexisting: Set<Pair<Long, Long>> = emptySet()
    )

    private fun merge(states: List<State>): State {
        fun values(v: List<Value?>): Value? {
            if (v.any { it == null }) return null
            if (v.distinct().size == 1) return v.first()
            val refs = v.filterIsInstance<Value.References>()
            if (refs.size != v.size || refs.map { it.encoding }.distinct().size != 1) return null
            return Value.References(refs.flatMap { it.addresses }.toSet(), refs.first().encoding)
        }
        fun fields(maps: List<Map<Long, Stored>>): Map<Long, Stored> = maps.first().keys.mapNotNull { key ->
            val cells = maps.map { it[key] }
            if (cells.any { it == null } || cells.map { it?.bytes }.distinct().size != 1) null
            else values(cells.map { it?.value })?.let { key to Stored(it, cells.first()!!.bytes) }
        }.toMap()
        val registers = states.first().registers.keys.mapNotNull { key -> values(states.map { it.registers[key] })?.let { key to it } }.toMap()
        val ids = states.flatMap { it.objects.keys }.toSet()
        return State(registers, fields(states.map { it.stack }), ids.associateWith { id ->
            fields(states.mapNotNull { it.objects[id] })
        }, states.flatMap { it.coexisting }.toSet())
    }

    private fun read(fields: Map<Long, Stored>, offset: Long, bytes: Int): Value? {
        val direct = fields[offset]
        if (direct?.bytes == bytes) return direct.value
        val containing = fields.entries.singleOrNull { it.key <= offset && it.key + it.value.bytes >= offset + bytes } ?: return null
        val number = containing.value.value as? Value.Number ?: return null
        val shift = ((offset - containing.key) * 8).toInt()
        val mask = if (bytes == 8) -1L else (1L shl (bytes * 8)) - 1
        return Value.Number((number.bits ushr shift) and mask)
    }

    private fun store(fields: Map<Long, Stored>, offset: Long, bytes: Int, value: Value?): Map<Long, Stored> =
        fields.filterKeys { it + fields.getValue(it).bytes <= offset || it >= offset + bytes }.toMutableMap().also {
            if (value != null) it[offset] = Stored(value, bytes)
        }

    private fun value(state: State, operand: String): Value? {
        NativeValueFlow.number(operand)?.let { return Value.Number(it) }
        NativeValueFlow.register(operand)?.let { return state.registers[it.name] }
        val memory = NativeValueFlow.memory(operand) ?: return null
        if (memory.index != null) return null
        if (memory.base == "rsp") return read(state.stack, memory.offset, memory.bytes)
        val pointers = state.registers[memory.base] as? Value.References ?: return null
        val fields = pointers.addresses.map { address -> read(state.objects[address.site].orEmpty(), address.offset + memory.offset, memory.bytes) }
        return fields.distinct().singleOrNull()
    }

    private fun transfer(insn: NativeValueFlow.Instruction, input: State): State {
        val args = insn.args
        val registers = input.registers.toMutableMap()
        var stack = input.stack
        val objects = input.objects.toMutableMap()
        fun write(destination: String, value: Value?) {
            val register = NativeValueFlow.register(destination)
            if (register != null) {
                val narrowed = when {
                    value is Value.Number && destination != register.name -> {
                        if (destination.matches(Regex("e[a-z]+|r\\d+d"))) Value.Number(value.bits and 0xffffffffL) else null
                    }
                    value is Value.References && destination != register.name && value.encoding == NativeValueFlow.Encoding.ADDRESS -> null
                    else -> value
                }
                if (narrowed == null) registers.remove(register.name) else registers[register.name] = narrowed
                return
            }
            val memory = NativeValueFlow.memory(destination) ?: return
            if (memory.base == "rsp" && memory.index == null) { stack = store(stack, memory.offset, memory.bytes, value); return }
            // References stored outside a tracked allocation escape; stop trusting them.
            val owner = input.registers[memory.base] as? Value.References
            if (owner == null || memory.index != null) {
                val mask = flow.reaching(insn.address, NativeValueFlow.Location.Register(memory.base)).singleOrNull()?.let { flow.instructions[it] }
                val cardOwner = mask?.takeIf { it.op == "and" }?.let { flow.pointer(it.address, NativeValueFlow.Location.Register(memory.base)) }
                if (cardOwner != null && freshAligned(cardOwner, insn.address) &&
                    NativeGcMetadata(flow).isCardWrite(insn.address, cardOwner, 16, knownAligned = true)) return
                if (value is Value.References) for (address in value.addresses) if (address.site in objects) objects[address.site] = emptyMap()
                // An unknown heap address might alias any tracked object.
                if (memory.base != "r15" && (memory.base != "r14" || memory.index != null)) {
                    for (id in objects.keys.toList()) {
                        val birth = flow.instructions[id]
                        val origin = if (birth?.op == "call") NativeValueFlow.Origin.Call(id, NativeValueFlow.number(birth.args.first()))
                            else birth?.args?.lastOrNull()?.let(NativeValueFlow::memory)?.let { NativeValueFlow.Origin.ThreadLocalLoad(id, it.offset) }
                        val size = objects[id].orEmpty().maxOfOrNull { it.key + it.value.bytes } ?: 0
                        if (origin == null || !NativeMemoryDisjoint(flow).excludes(insn.address, memory,
                                NativeValueFlow.Pointer(setOf(origin), NativeValueFlow.Encoding.ADDRESS), size)) objects[id] = emptyMap()
                    }
                }
                return
            }
            for (address in owner.addresses) {
                objects[address.site] = store(objects[address.site].orEmpty(), address.offset + memory.offset, memory.bytes,
                    value.takeIf { owner.addresses.all { other ->
                        other == address || (other.site != address.site &&
                            (minOf(other.site, address.site) to maxOf(other.site, address.site)) !in input.coexisting)
                    } })
            }
        }
        val op = insn.op
        if (op in setOf("mov", "movabs", "movq", "movd")) {
            val source = NativeValueFlow.memory(args.last())
            val result = if (source?.base == "r15" && source.index == null && source.bytes == 8) {
                Value.References(setOf(Address(insn.address)))
            } else value(input, args.last())
            write(args.first(), result)
        } else if (op == "lea") {
            val memory = NativeValueFlow.memory(args.last())
            val result = when {
                memory == null -> null
                memory.base == "r14" && memory.index == null -> Value.Image(memory.offset)
                memory.base == "r14" && memory.index != null && memory.scale == 8 && memory.offset == 0L ->
                    (input.registers[memory.index] as? Value.References)?.takeIf { it.encoding == NativeValueFlow.Encoding.COMPRESSED_REFERENCE }
                        ?.copy(encoding = NativeValueFlow.Encoding.ADDRESS)
                memory.index == null -> (input.registers[memory.base] as? Value.References)?.takeIf { it.encoding == NativeValueFlow.Encoding.ADDRESS }
                    ?.let { refs -> refs.copy(addresses = refs.addresses.map { it.copy(offset = it.offset + memory.offset) }.toSet()) }
                else -> null
            }
            write(args.first(), result)
        } else if (op in setOf("sub", "shr", "shl")) {
            val prior = value(input, args.first())
            val result = when {
                op == "sub" && args.last() == "r14" -> when (prior) {
                    is Value.References -> prior.takeIf { it.encoding == NativeValueFlow.Encoding.ADDRESS }?.copy(encoding = NativeValueFlow.Encoding.HEAP_RELATIVE)
                    is Value.Image -> prior.takeIf { it.encoding == NativeValueFlow.Encoding.ADDRESS }?.copy(encoding = NativeValueFlow.Encoding.HEAP_RELATIVE)
                    else -> null
                }
                op == "shr" && NativeValueFlow.number(args.last()) == 3L ->
                    (prior as? Value.References)?.takeIf { it.encoding == NativeValueFlow.Encoding.HEAP_RELATIVE }?.copy(encoding = NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
                op == "shl" && NativeValueFlow.number(args.last()) == 2L ->
                    (prior as? Value.Image)?.takeIf { it.encoding == NativeValueFlow.Encoding.HEAP_RELATIVE }?.let { hubClass(it.offset)?.let(Value::Header) }
                else -> null
            }
            write(args.first(), result)
        } else if (op == "xor" && args.first() == args.last()) {
            write(args.first(), Value.Number(0))
        } else if (op == "call") {
            val name = NativeValueFlow.number(args.first())?.let(callName)
            val header = input.registers["rdi"] as? Value.Header
            val allocation = io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(name) && header != null
            if (!allocation) objects.keys.toList().forEach { objects[it] = emptyMap() }
            for (register in listOf("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11")) registers.remove(register)
            if (allocation) {
                var fields = mapOf(0L to Stored(header!!, 4))
                if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(name)) {
                    val length = input.registers["rsi"] as? Value.Number
                    if (length != null) fields = fields + (4L to Stored(length, 4))
                }
                objects[insn.address] = fields
                registers["rax"] = Value.References(setOf(Address(insn.address)))
            }
        } else {
            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return State()
            for (register in effects.writes) registers.remove(register)
            val memory = args.firstOrNull()?.let(NativeValueFlow::memory)
            if (memory != null && op !in setOf("cmp", "test", "nop", "bt") && !op.startsWith("prefetch") && !op.startsWith("j")) {
                write(args.first(), null)
            }
        }
        val coexisting = input.coexisting.toMutableSet()
        for (fresh in objects.keys - input.objects.keys) for (other in objects.keys) {
            if (fresh != other) coexisting.add(minOf(fresh, other) to maxOf(fresh, other))
        }
        return State(registers, stack, objects, coexisting)
    }

    /** Prove the argument is a String backed by a zero-length byte[] on every path. */
    fun emptyString(before: Long, operand: String): Boolean {
        val register = NativeValueFlow.register(operand)?.name ?: return false
        val ancestors = HashSet<Long>(); val todo = ArrayDeque<Long>(); todo.add(before)
        while (todo.isNotEmpty()) { val at = todo.removeLast(); if (ancestors.add(at)) todo.addAll(flow.predecessors[at].orEmpty()) }
        val entry = flow.instructions.keys.minOrNull() ?: return false
        if (entry !in ancestors) return false
        val inputs = HashMap<Long, State>(); val outputs = HashMap<Long, State>()
        todo.add(entry)
        var iterations = 0
        while (todo.isNotEmpty()) {
            if (++iterations > 20_000) return false
            val at = todo.removeFirst()
            val predecessors = flow.predecessors[at].orEmpty().filter { it in ancestors }
            // Only acyclic construction regions are supported. Missing predecessors
            // cannot be silently ignored when proving a value on all paths.
            if (at != entry && predecessors.any { it !in outputs }) continue
            val input = if (at == entry) State() else merge(predecessors.map { outputs.getValue(it) })
            if (inputs[at] == input) continue
            inputs[at] = input
            if (at == before) continue
            outputs[at] = transfer(flow.instructions.getValue(at), input)
            todo.addAll(flow.successors[at].orEmpty().filter { it in ancestors })
        }
        val state = inputs[before] ?: return false
        val strings = state.registers[register] as? Value.References ?: return false
        if (strings.encoding != NativeValueFlow.Encoding.ADDRESS || strings.addresses.isEmpty()) return false
        return strings.addresses.all { string ->
            val fields = state.objects[string.site].orEmpty()
            if (read(fields, string.offset, 4) != Value.Header("java.lang.String")) return@all false
            val arrays = read(fields, string.offset + 4, 4) as? Value.References ?: return@all false
            arrays.encoding == NativeValueFlow.Encoding.COMPRESSED_REFERENCE && arrays.addresses.isNotEmpty() && arrays.addresses.all { array ->
                val contents = state.objects[array.site].orEmpty()
                read(contents, array.offset, 4) == Value.Header("[B") && read(contents, array.offset + 4, 4) == Value.Number(0)
            }
        }
    }

    companion object {
        private const val SLOW_INSTANCE = "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance"
        private const val SLOW_ARRAY = "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray"
    }
}
