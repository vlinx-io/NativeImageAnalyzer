package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.core.TargetAbi

/**
 * A read-only view of native definitions, independent of the structured CFG and textual IR.
 * In particular, storing an object header does not define the base register. IR0's
 * `base = Class{T}` representation cannot be used to distinguish runtime allocations.
 */
internal class NativeValueFlow private constructor(
    val instructions: Map<Long, Instruction>,
    private val entryArguments: Boolean,
    val exceptionTargets: Map<Long, Set<Long>>,
    val terminatingCalls: Set<Long>,
    val preservedCalls: Map<Long, Set<String>>,
    private val entryPointerRegisters: Set<String>,
    val abi: TargetAbi = TargetAbi.LINUX_AMD64
) {
    data class Instruction(
        val address: Long,
        val size: Int,
        val mnemonic: String,
        val operands: String,
        val arm64: Boolean = false
    ) {
        val args: List<String> = splitOperands(operands)
        val op: String = mnemonic.lowercase()
        // These facts depend only on immutable instruction text. Reaching-
        // definition queries revisit the same instruction for many locations.
        val writeEffects: InsnWriteEffects.Effect? by lazy { InsnWriteEffects.of(mnemonic, operands, arm64) }
        val stackTarget: Location.Stack? by lazy {
            if (!arm64) stack(args.firstOrNull().orEmpty())
            else arm64StackStoreTargets().firstOrNull()
        }
        val stackTargets: List<Location.Stack> by lazy {
            if (!arm64) listOfNotNull(stackTarget) else arm64StackStoreTargets()
        }

        private fun arm64StackStoreTargets(): List<Location.Stack> {
            if (op in setOf("str", "stur", "stlr", "strb", "sturb", "stlrb", "strh", "sturh", "stlrh")) {
                val w = arm64AccessWidth(op, args.firstOrNull().orEmpty())
                val mem = memory(args.getOrNull(1).orEmpty(), arm64 = true, defaultBytes = w) ?: return emptyList()
                if (mem.base != "sp" || mem.index != null || mem.bytes == 0) return emptyList()
                return listOf(Location.Stack(mem.offset, mem.bytes))
            }
            if (op in setOf("stp", "stnp")) {
                val w = arm64AccessWidth(op, args.firstOrNull().orEmpty())
                val mem = memory(args.getOrNull(2).orEmpty(), arm64 = true, defaultBytes = w) ?: return emptyList()
                if (mem.base != "sp" || mem.index != null || mem.bytes == 0) return emptyList()
                return listOf(Location.Stack(mem.offset, mem.bytes), Location.Stack(mem.offset + mem.bytes, mem.bytes))
            }
            return emptyList()
        }
    }

    sealed interface Location {
        data class Register(val name: String) : Location
        data class Stack(val offset: Long, val bytes: Int) : Location
    }

    data class Memory(val base: String, val index: String?, val scale: Int, val offset: Long, val bytes: Int)

    sealed interface Origin {
        data class Argument(val register: String) : Origin
        data class ThreadLocalLoad(val address: Long, val offset: Long) : Origin
        data class Call(val address: Long, val target: Long?) : Origin
        data class ImageObject(val offset: Long) : Origin
        data class ImageArrayElement(val address: Long, val offset: Long, val index: String, val scale: Int) : Origin
    }

    enum class Encoding { ADDRESS, HEAP_RELATIVE, COMPRESSED_REFERENCE, OBJECT_HEADER }
    data class Pointer(val origins: Set<Origin>, val encoding: Encoding)
    data class Writes(val sites: Set<Long>, val missing: Set<Long>)

    val predecessors = instructions.keys.associateWith { linkedSetOf<Long>() }
    val successors = instructions.keys.associateWith { linkedSetOf<Long>() }
    private val entry = instructions.keys.minOrNull()!!
    private val reachable = linkedSetOf<Long>()
    val writtenRegisters: Set<String>
    private val definitions = HashMap<Pair<Long, Location>, Set<Long>>()
    private val pointers = HashMap<Pair<Long, Location>, Pointer?>()
    private val resolving = HashSet<Pair<Long, Location>>()

    private val callPreservedFixed: Set<String> = abi.callPreservedFixed

    init {
        for ((address, insn) in instructions) {
            val next = address + insn.size
            val edges = when {
                address in terminatingCalls -> emptyList()
                insn.op in (if (abi.isAarch64) ARM_TERMINAL_OPS else TERMINAL_OPS) -> emptyList()
                isUnconditionalJump(insn) -> listOfNotNull(branchTarget(insn))
                isConditionalBranch(insn) -> listOfNotNull(branchTarget(insn), next)
                else -> listOf(next)
            }
            for (edge in edges) if (edge in instructions) {
                successors.getValue(address).add(edge)
                predecessors.getValue(edge).add(address)
            }
        }
        for ((from, targets) in exceptionTargets) for (target in targets) {
            successors.getValue(from).add(target)
            predecessors.getValue(target).add(from)
        }
        // Alignment instructions after unconditional transfers have no entry edge. Keeping
        // their fallthrough predecessor would invent an undefined path into a real block.
        val todo = ArrayDeque<Long>()
        todo.add(entry)
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (reachable.add(address)) todo.addAll(successors.getValue(address))
        }
        val written = HashSet<String>()
        for (address in instructions.keys) {
            if (address !in reachable) {
                predecessors.getValue(address).clear()
                successors.getValue(address).clear()
            } else {
                predecessors.getValue(address).removeAll { it !in reachable }
                val insn = instructions.getValue(address)
                if (!isCall(insn)) written.addAll(insn.writeEffects!!.writes)
            }
        }
        writtenRegisters = written
    }

    companion object {
        private const val ENTRY = Long.MIN_VALUE
        private val ENTRY_ONLY = setOf(ENTRY)
        private val TERMINAL_OPS = setOf("ret", "retf", "ud2", "int3", "hlt")
        private val ARM_TERMINAL_OPS = setOf("ret", "brk", "hlt", "udf")
        private val CALL_PRESERVED_FIXED = setOf("rsp", "r14", "r15")
        private val STACK_ADJ_OPS = setOf("push", "pop", "pushfq", "popfq", "enter", "leave")
        private val NON_STORE_OPS = setOf("cmp", "test", "lea", "nop", "prefetchnta")
        private val MEMORY = Regex("""\[([^]]+)]""")
        private val TERM = Regex("""([+-]?)([^+-]+)""")

        fun splitOperands(operands: String): List<String> {
            if (operands.isBlank()) return listOf("")
            val out = ArrayList<String>()
            val cur = StringBuilder()
            var depth = 0
            for (c in operands) {
                when (c) {
                    '[', '{', '(' -> { depth++; cur.append(c) }
                    ']', '}', ')' -> { depth--; cur.append(c) }
                    ',' -> if (depth == 0) { out.add(cur.toString().trim()); cur.setLength(0) } else cur.append(c)
                    else -> cur.append(c)
                }
            }
            if (cur.isNotBlank()) out.add(cur.toString().trim())
            return out
        }

        fun isCall(insn: Instruction): Boolean =
            if (insn.arm64) insn.op == "bl" || insn.op == "blr" else insn.op == "call"

        fun callTarget(insn: Instruction): Long? =
            if (!isCall(insn)) null else if (insn.arm64 && insn.op == "blr") null else number(insn.args.firstOrNull().orEmpty())

        fun isUnconditionalJump(insn: Instruction): Boolean =
            if (insn.arm64) insn.op == "b" else insn.op == "jmp"

        fun isConditionalBranch(insn: Instruction): Boolean =
            if (insn.arm64) insn.op.startsWith("b.") || insn.op in setOf("cbz", "cbnz", "tbz", "tbnz")
            else insn.op.startsWith("j") && insn.op != "jmp"

        fun branchTarget(insn: Instruction): Long? = if (insn.arm64) {
            when {
                insn.op == "b" || insn.op.startsWith("b.") -> number(insn.args.firstOrNull().orEmpty())
                insn.op == "cbz" || insn.op == "cbnz" -> number(insn.args.getOrNull(1).orEmpty())
                insn.op == "tbz" || insn.op == "tbnz" -> number(insn.args.getOrNull(2).orEmpty())
                else -> null
            }
        } else {
            if (insn.op.startsWith("j")) number(insn.args.firstOrNull().orEmpty()) else null
        }

        fun isIndirectBranch(insn: Instruction): Boolean = if (insn.arm64) {
            insn.op == "br" || ((isUnconditionalJump(insn) || isConditionalBranch(insn)) && branchTarget(insn) == null)
        } else {
            insn.op.startsWith("j") && number(insn.args.firstOrNull().orEmpty()) == null
        }

        fun arm64AccessWidth(op: String, regOperand: String): Int = when {
            op.endsWith("b") || op.endsWith("sb") -> 1
            op.endsWith("h") || op.endsWith("sh") -> 2
            op.endsWith("sw") -> 4
            else -> {
                val r = regOperand.trim().lowercase()
                when {
                    r.startsWith("w") -> 4
                    r.startsWith("x") || r == "sp" || r == "fp" || r == "lr" -> 8
                    r.startsWith("s") -> 4
                    r.startsWith("d") -> 8
                    r.startsWith("q") || r.startsWith("v") -> 16
                    else -> 8
                }
            }
        }

        fun create(
            insns: List<Instruction>,
            entryArguments: Boolean = false,
            exceptionTargets: Map<Long, Set<Long>> = emptyMap(),
            terminatingCalls: Set<Long> = emptySet(),
            preservedCalls: Map<Long, Set<String>> = emptyMap(),
            entryPointerRegisters: Set<String>? = null,
            abi: TargetAbi = if (insns.firstOrNull()?.arm64 == true) TargetAbi.DARWIN_AARCH64 else TargetAbi.LINUX_AMD64
        ): NativeValueFlow? {
            if (insns.isEmpty() || insns.size > 20_000) return null
            val indexed = insns.associateBy { it.address }
            if (indexed.size != insns.size) return null
            // An indirect jump may reach any block. Omitting that edge would make a proof unsound.
            if (insns.any { isIndirectBranch(it) }) return null
            if (insns.any { it.writeEffects == null }) return null
            if (exceptionTargets.any { (from, targets) -> from !in indexed || targets.any { it !in indexed } }) return null
            if (terminatingCalls.any { indexed[it]?.let(::isCall) != true }) return null
            val entryPtrs = entryPointerRegisters ?: abi.intParamSet
            return NativeValueFlow(indexed, entryArguments, exceptionTargets, terminatingCalls, preservedCalls, entryPtrs, abi)
        }

        fun number(text: String): Long? = try {
            val raw = text.trim()
            val value = if (raw.startsWith("#")) raw.substring(1).trim() else raw
            when {
                value.startsWith("-0x") -> -java.lang.Long.parseUnsignedLong(value.substring(3), 16)
                value.startsWith("0x") -> java.lang.Long.parseUnsignedLong(value.substring(2), 16)
                else -> value.toLongOrNull()
            }
        } catch (_: NumberFormatException) { null }

        fun register(text: String, arm64: Boolean = false): Location.Register? =
            InsnWriteEffects.registerOf(text, arm64)?.let { Location.Register(it) }

        fun memory(text: String, arm64: Boolean = false, defaultBytes: Int = 0): Memory? {
            if (arm64) return arm64Memory(text, defaultBytes)
            val open = text.indexOf('[')
            if (open < 0) return null
            val close = text.indexOf(']', open + 1)
            if (close < 0) return null
            for (k in 0 until open) if (text[k] == ':') return null
            val bytes = when {
                open == 0 -> defaultBytes
                else -> {
                    val prefix = text.substring(0, open)
                    when {
                        hasWord(prefix, "qword") -> 8
                        hasWord(prefix, "dword") -> 4
                        hasWord(prefix, "byte") -> 1
                        hasWord(prefix, "word") -> 2
                        hasWord(prefix, "xmmword") -> 16
                        hasWord(prefix, "ymmword") -> 32
                        hasWord(prefix, "zmmword") -> 64
                        else -> defaultBytes
                    }
                }
            }
            var base: String? = null
            var index: String? = null
            var scale = 1
            var offset = 0L
            var pos = open + 1
            while (pos < close) {
                while (pos < close && text[pos] == ' ') pos++
                if (pos >= close) break
                var sign = 1
                if (text[pos] == '+') {
                    pos++
                } else if (text[pos] == '-') {
                    sign = -1
                    pos++
                }
                while (pos < close && text[pos] == ' ') pos++
                val start = pos
                while (pos < close && text[pos] != '+' && text[pos] != '-') pos++
                var end = pos
                while (end > start && text[end - 1] == ' ') end--
                if (start >= end) return null
                val rawPart = text.substring(start, end)
                val part = if (' ' in rawPart) rawPart.replace(" ", "") else rawPart
                val literal = number(part)
                if (literal != null) { offset += sign * literal; continue }
                if (sign < 0) return null
                val star = part.indexOf('*')
                val regToken = if (star < 0) part else part.substring(0, star)
                val reg = if (regToken == "rip") "rip" else register(regToken)?.name ?: return null
                if (regToken != reg) return null // Address-size truncation is not a 64-bit pointer copy.
                if (star < 0 && base == null) base = reg
                else {
                    if (index != null) return null
                    if (star >= 0 && part.indexOf('*', star + 1) >= 0) return null
                    index = reg
                    scale = if (star >= 0) part.substring(star + 1).toIntOrNull() ?: return null else 1
                    if (scale != 1 && scale != 2 && scale != 4 && scale != 8) return null
                }
            }
            return Memory(base ?: return null, index, scale, offset, bytes)
        }

        fun arm64Memory(insn: Instruction, operand: String): Memory? =
            arm64Memory(operand, arm64AccessWidth(insn.op, insn.args.firstOrNull().orEmpty()))

        fun arm64Memory(text: String, defaultBytes: Int): Memory? {
            val raw = text.trim()
            val bracket = if (raw.endsWith("]!")) raw.dropLast(1) else raw
            if (!bracket.startsWith("[") || !bracket.endsWith("]")) return null
            val parts = bracket.substring(1, bracket.length - 1).split(',').map { it.trim() }.filter { it.isNotEmpty() }
            if (parts.isEmpty()) return null
            val base = register(parts[0], arm64 = true)?.name ?: return null
            if (parts.size == 1) return Memory(base, null, 1, 0L, defaultBytes)
            if (parts.size == 2) {
                number(parts[1])?.let { return Memory(base, null, 1, it, defaultBytes) }
                val idx = register(parts[1], arm64 = true)?.name ?: return null
                return Memory(base, idx, 1, 0L, defaultBytes)
            }
            if (parts.size == 3) {
                val idx = register(parts[1], arm64 = true)?.name ?: return null
                val mod = parts[2].trim().lowercase()
                val scale = if (mod.startsWith("lsl")) {
                    val shift = number(mod.removePrefix("lsl"))?.toInt() ?: return null
                    if (shift !in 0..3) return null
                    1 shl shift
                } else 1
                return Memory(base, idx, scale, 0L, defaultBytes)
            }
            return null
        }

        private fun hasWord(s: String, word: String): Boolean {
            var idx = s.indexOf(word)
            while (idx >= 0) {
                val leftOk = idx == 0 || !s[idx - 1].isLetterOrDigit() && s[idx - 1] != '_'
                val rightEnd = idx + word.length
                val rightOk = rightEnd == s.length || !s[rightEnd].isLetterOrDigit() && s[rightEnd] != '_'
                if (leftOk && rightOk) return true
                idx = s.indexOf(word, idx + 1)
            }
            return false
        }

        fun stack(text: String, arm64: Boolean = false, defaultBytes: Int = 0): Location.Stack? {
            val mem = memory(text, arm64, defaultBytes) ?: return null
            val sp = if (arm64) "sp" else "rsp"
            if (mem.base != sp || mem.index != null || mem.bytes == 0) return null
            return Location.Stack(mem.offset, mem.bytes)
        }
    }

    private fun writes(insn: Instruction, location: Location): Boolean = when (location) {
        is Location.Register -> {
            // Graal Java calls can overwrite all allocatable registers. This deliberately does
            // not borrow the native System V callee-saved set for Java/foreign calls.
            if (isCall(insn)) location.name !in callPreservedFixed && location.name !in preservedCalls[insn.address].orEmpty()
            else location.name in insn.writeEffects!!.writes
        }
        is Location.Stack -> {
            val sp = abi.stackPtrReg
            if (abi.isAarch64) {
                (!isCall(insn) && sp in insn.writeEffects!!.writes) ||
                    insn.stackTargets.any { target ->
                        target.offset < location.offset + location.bytes && location.offset < target.offset + target.bytes
                    }
            } else {
                val target = insn.stackTarget
                // Stack offsets belong to the current frame position. A balanced call returns
                // to it, but an explicit adjustment or push/pop invalidates earlier slots.
                insn.op in STACK_ADJ_OPS ||
                    (!isCall(insn) && sp in insn.writeEffects!!.writes) ||
                    (target != null && insn.op !in NON_STORE_OPS &&
                        target.offset < location.offset + location.bytes && location.offset < target.offset + target.bytes)
            }
        }
    }

    /** The entry marker is kept: a path with no definition is not an empty/unreachable path. */
    fun reaching(before: Long, location: Location): Set<Long> {
        if (location is Location.Register && location.name in callPreservedFixed && location.name !in writtenRegisters) {
            return ENTRY_ONLY
        }
        val key = before to location
        definitions[key]?.let { return it }
        // Fast path for straight-line single-predecessor chains (zero allocations when hitting a write/cache/entry).
        var cur = before
        var hops = 0
        while (hops < 64) {
            if (cur == entry) {
                definitions[key] = ENTRY_ONLY
                return ENTRY_ONLY
            }
            val preds = predecessors[cur]
            if (preds == null || preds.isEmpty()) {
                definitions[key] = ENTRY_ONLY
                return ENTRY_ONLY
            }
            if (preds.size != 1) break
            val prev = preds.first()
            if (prev == cur) break
            if (cur in exceptionTargets[prev].orEmpty() && location is Location.Register &&
                location.name !in callPreservedFixed) {
                definitions[key] = ENTRY_ONLY
                return ENTRY_ONLY
            }
            if (writes(instructions.getValue(prev), location)) {
                val res = setOf(prev)
                definitions[key] = res
                return res
            }
            definitions[prev to location]?.let { cached ->
                definitions[key] = cached
                return cached
            }
            cur = prev
            hops++
        }
        val found = linkedSetOf<Long>()
        val seen = HashSet<Long>()
        val todo = ArrayDeque<Pair<Long, Long>>()
        predecessors[before].orEmpty().forEach { todo.add(it to before) }
        if (todo.isEmpty() || before == entry) found.add(ENTRY)
        val seenEdges = HashSet<Pair<Long, Long>>()
        while (todo.isNotEmpty()) {
            val edge = todo.removeLast()
            if (!seenEdges.add(edge)) continue
            val (address, successor) = edge
            // An exceptional call edge supplies an exception, never the normal return value.
            if (successor in exceptionTargets[address].orEmpty() && location is Location.Register &&
                location.name !in callPreservedFixed) {
                found.add(ENTRY)
                continue
            }
            if (!seen.add(address)) continue
            if (writes(instructions.getValue(address), location)) found.add(address)
            else {
                val cached = definitions[address to location]
                if (cached != null) {
                    found.addAll(cached)
                } else {
                    val previous = predecessors.getValue(address)
                    if (previous.isEmpty() || address == entry) found.add(ENTRY)
                    previous.forEach { todo.add(it to address) }
                }
            }
        }
        if (found.isEmpty()) found.add(ENTRY)
        definitions[key] = found
        return found
    }

    fun pointer(before: Long, location: Location): Pointer? {
        if (before !in reachable) return null
        val key = before to location
        if (pointers.containsKey(key)) return pointers[key]
        if (!resolving.add(key)) return null
        // Follow full-width copy SCCs before evaluating pointer producers. A
        // loop carrying an unchanged reference is not an unknown pointer; every
        // non-copy root still has to prove the same encoding.
        val roots = linkedSetOf<Pair<Long, Location>>()
        val seenCopies = HashSet<Pair<Long, Location>>()
        val todo = ArrayDeque<Pair<Long, Location>>()
        todo.add(key)
        while (todo.isNotEmpty()) {
            val use = todo.removeLast()
            if (!seenCopies.add(use)) continue
            for (address in reaching(use.first, use.second)) {
                val insn = instructions[address]
                if (abi.isAarch64) {
                    val copySrc = insn?.let { arm64WideCopySource(it, use.second) }
                    if (copySrc != null) todo.add(address to copySrc)
                    else roots.add(address to use.second)
                    continue
                }
                val target = insn?.args?.firstOrNull()
                val source = insn?.args?.lastOrNull()
                val sourceLocation = source?.let { register(it) ?: stack(it) }
                val targetLocation = target?.let { register(it) ?: stack(it) }
                fun wide(text: String?, loc: Location?): Boolean = when (loc) {
                    is Location.Register -> text == loc.name
                    is Location.Stack -> loc.bytes == 8
                    else -> false
                }
                if (insn?.op == "mov" && targetLocation == use.second &&
                    wide(target, targetLocation) && wide(source, sourceLocation)) {
                    todo.add(address to sourceLocation!!)
                } else roots.add(address to use.second)
            }
        }
        val values = roots.map { (address, root) ->
            if (address == ENTRY && entryArguments && root is Location.Register &&
                root.name in entryPointerRegisters) {
                Pointer(setOf(Origin.Argument(root.name)), Encoding.ADDRESS)
            } else instructions[address]?.let { pointerDefinition(it, root) }
        }
        resolving.remove(key)
        val result = if (values.isEmpty() || values.any { it == null } || values.map { it?.encoding }.distinct().size != 1) null
        else Pointer(values.flatMap { it!!.origins }.toSet(), values.first()!!.encoding)
        pointers[key] = result
        return result
    }

    private fun arm64WideCopySource(insn: Instruction, target: Location): Location? = when (target) {
        is Location.Register -> when {
            insn.op == "mov" && insn.args.size == 2 && insn.args[0] == target.name ->
                register(insn.args[1], arm64 = true)?.takeIf { insn.args[1] == it.name }
            insn.op in setOf("ldr", "ldur") && insn.args.size == 2 && insn.args[0] == target.name ->
                stack(insn.args[1], arm64 = true, defaultBytes = 8)?.takeIf { it.bytes == 8 }
            insn.op in setOf("ldp", "ldnp") && insn.args.size == 3 -> {
                val slot = stack(insn.args[2], arm64 = true, defaultBytes = 8)
                when {
                    slot == null -> null
                    insn.args[0] == target.name -> slot
                    insn.args[1] == target.name -> Location.Stack(slot.offset + 8, 8)
                    else -> null
                }
            }
            else -> null
        }
        is Location.Stack -> if (target.bytes != 8) null else when {
            insn.op in setOf("str", "stur") && insn.args.size == 2 &&
                stack(insn.args[1], arm64 = true, defaultBytes = 8) == target ->
                register(insn.args[0], arm64 = true)?.takeIf { insn.args[0] == it.name }
            insn.op in setOf("stp", "stnp") && insn.args.size == 3 -> {
                val baseSlot = stack(insn.args[2], arm64 = true, defaultBytes = 8)
                when {
                    baseSlot == null -> null
                    baseSlot == target -> register(insn.args[0], arm64 = true)?.takeIf { insn.args[0] == it.name }
                    Location.Stack(baseSlot.offset + 8, 8) == target ->
                        register(insn.args[1], arm64 = true)?.takeIf { insn.args[1] == it.name }
                    else -> null
                }
            }
            else -> null
        }
    }

    private fun arm64PointerDefinition(insn: Instruction, location: Location): Pointer? {
        if (isCall(insn)) {
            return if (location == Location.Register(abi.intReturnReg))
                Pointer(setOf(Origin.Call(insn.address, callTarget(insn))), Encoding.ADDRESS) else null
        }
        if (location is Location.Stack) {
            if (insn.op in setOf("str", "stur") && insn.args.size == 2) {
                val slot = stack(insn.args[1], arm64 = true, defaultBytes = arm64AccessWidth(insn.op, insn.args[0]))
                if (slot != location) return null
                val srcReg = register(insn.args[0], arm64 = true) ?: return null
                val v = pointer(insn.address, srcReg) ?: return null
                if (location.bytes < 8 && v.encoding == Encoding.ADDRESS) return null
                return v
            }
            if (insn.op in setOf("stp", "stnp") && insn.args.size == 3) {
                val w = arm64AccessWidth(insn.op, insn.args[0])
                val baseSlot = stack(insn.args[2], arm64 = true, defaultBytes = w) ?: return null
                val regArg = when (location) {
                    baseSlot -> insn.args[0]
                    Location.Stack(baseSlot.offset + w, w) -> insn.args[1]
                    else -> return null
                }
                val srcReg = register(regArg, arm64 = true) ?: return null
                val v = pointer(insn.address, srcReg) ?: return null
                if (location.bytes < 8 && v.encoding == Encoding.ADDRESS) return null
                return v
            }
            return null
        }
        val regLoc = location as Location.Register
        when (insn.op) {
            "mov" -> {
                if (insn.args.size != 2) return null
                val srcReg = register(insn.args[1], arm64 = true) ?: return null
                val v = pointer(insn.address, srcReg) ?: return null
                val narrow = insn.args[0] != regLoc.name || insn.args[1] != srcReg.name
                if (narrow && v.encoding == Encoding.ADDRESS) return null
                return v
            }
            "ldr", "ldur" -> {
                if (insn.args.size != 2) return null
                val w = arm64AccessWidth(insn.op, insn.args[0])
                val mem = memory(insn.args[1], arm64 = true, defaultBytes = w) ?: return null
                if (mem.base == "sp" && mem.index == null) return pointer(insn.address, Location.Stack(mem.offset, w))
                if (mem.base == abi.threadReg && mem.index == null && w == 8) {
                    return Pointer(setOf(Origin.ThreadLocalLoad(insn.address, mem.offset)), Encoding.ADDRESS)
                }
                return null
            }
            "ldp", "ldnp" -> {
                if (insn.args.size != 3) return null
                val w = arm64AccessWidth(insn.op, insn.args[0])
                val idx = when {
                    register(insn.args[0], arm64 = true) == regLoc -> 0
                    register(insn.args[1], arm64 = true) == regLoc -> 1
                    else -> return null
                }
                val mem = memory(insn.args[2], arm64 = true, defaultBytes = w) ?: return null
                val off = mem.offset + idx * w
                if (mem.base == "sp" && mem.index == null) return pointer(insn.address, Location.Stack(off, w))
                if (mem.base == abi.threadReg && mem.index == null && w == 8) {
                    return Pointer(setOf(Origin.ThreadLocalLoad(insn.address, off)), Encoding.ADDRESS)
                }
                return null
            }
            "sub" -> {
                if (insn.args.size == 3 && insn.args[2] == abi.heapBaseReg) {
                    val srcReg = register(insn.args[1], arm64 = true) ?: return null
                    val before = pointer(insn.address, srcReg) ?: return null
                    return before.takeIf { it.encoding == Encoding.ADDRESS }?.copy(encoding = Encoding.HEAP_RELATIVE)
                }
                return null
            }
            "lsr" -> {
                if (insn.args.size == 3 && number(insn.args[2]) == 3L) {
                    val srcReg = register(insn.args[1], arm64 = true) ?: return null
                    val before = pointer(insn.address, srcReg) ?: return null
                    return before.takeIf { it.encoding == Encoding.HEAP_RELATIVE }?.copy(encoding = Encoding.COMPRESSED_REFERENCE)
                }
                return null
            }
            "lsl" -> {
                if (insn.args.size == 3 && number(insn.args[2]) == 2L) {
                    val srcReg = register(insn.args[1], arm64 = true) ?: return null
                    val before = pointer(insn.address, srcReg) ?: return null
                    return before.takeIf { it.encoding == Encoding.HEAP_RELATIVE }?.copy(encoding = Encoding.OBJECT_HEADER)
                }
                return null
            }
            "add" -> {
                // `add xD, x27, xIdx, lsl #3` (compressed ref decode OR constant heap object!)
                if (insn.args.size == 4 && insn.args[1] == abi.heapBaseReg && insn.args[3].lowercase().replace(" ", "") == "lsl#3") {
                    val idxReg = register(insn.args[2], arm64 = true) ?: return null
                    arm64Const32(insn.address, idxReg)?.let { c ->
                        return Pointer(setOf(Origin.ImageObject((c and 0xffffffffL) shl 3)), Encoding.ADDRESS)
                    }
                    val before = pointer(insn.address, idxReg) ?: return null
                    return before.takeIf { it.encoding == Encoding.COMPRESSED_REFERENCE }?.copy(encoding = Encoding.ADDRESS)
                }
                return null
            }
        }
        return null
    }

    /** Resolve `movz wN, #lo` (+ optional `movk wN, #hi, lsl #16`) constant before [before]. */
    private fun arm64Const32(before: Long, reg: Location.Register): Long? {
        val def = reaching(before, reg).singleOrNull() ?: return null
        val i = instructions[def] ?: return null
        return when (i.op) {
            "movz" -> {
                val imm = number(i.args.getOrNull(1).orEmpty()) ?: return null
                val shift = if (i.args.size == 3) number(i.args[2].lowercase().removePrefix("lsl"))?.toInt() ?: return null else 0
                (imm and 0xffffL) shl shift
            }
            "movk" -> {
                val imm = number(i.args.getOrNull(1).orEmpty()) ?: return null
                val shift = if (i.args.size == 3) number(i.args[2].lowercase().removePrefix("lsl"))?.toInt() ?: return null else 0
                val prev = arm64Const32(i.address, reg) ?: return null
                (prev and (0xffffL shl shift).inv()) or ((imm and 0xffffL) shl shift)
            }
            else -> null
        }
    }

    private fun pointerDefinition(insn: Instruction, location: Location): Pointer? {
        if (abi.isAarch64) return arm64PointerDefinition(insn, location)
        val src = insn.args.lastOrNull() ?: return null
        if (location is Location.Stack && insn.stackTarget != location) return null
        if (insn.op == "call") {
            return if (location == Location.Register("rax"))
                Pointer(setOf(Origin.Call(insn.address, number(src))), Encoding.ADDRESS) else null
        }
        if (insn.op in setOf("mov", "movabs", "movq", "movd")) {
            val sourceReg = register(src)
            if (sourceReg != null) {
                val value = pointer(insn.address, sourceReg) ?: return null
                // A 32-bit copy of a native address is not a pointer copy.
                val destReg = register(insn.args[0])
                val narrow = src != sourceReg.name ||
                    (destReg != null && insn.args[0].trim() != destReg.name) ||
                    (location is Location.Stack && location.bytes < 8)
                if (narrow && value.encoding == Encoding.ADDRESS) return null
                return value
            }
            val mem = memory(src) ?: return null
            stack(src)?.let { return pointer(insn.address, it) }
            if (mem.base == "r15" && mem.index == null && mem.bytes == 8) {
                return Pointer(setOf(Origin.ThreadLocalLoad(insn.address, mem.offset)), Encoding.ADDRESS)
            }
            if (mem.base == "r14" && mem.index != null && mem.bytes == 4 && mem.scale == 4) {
                return Pointer(setOf(Origin.ImageArrayElement(insn.address, mem.offset, mem.index, mem.scale)), Encoding.COMPRESSED_REFERENCE)
            }
            return null
        }
        if (insn.op == "sub" && src == "r14") {
            val before = pointer(insn.address, location) ?: return null
            return before.takeIf { it.encoding == Encoding.ADDRESS }?.copy(encoding = Encoding.HEAP_RELATIVE)
        }
        if (insn.op == "shr" && number(src) == 3L) {
            val before = pointer(insn.address, location) ?: return null
            return before.takeIf { it.encoding == Encoding.HEAP_RELATIVE }?.copy(encoding = Encoding.COMPRESSED_REFERENCE)
        }
        if (insn.op == "shl" && number(src) == 2L) {
            val before = pointer(insn.address, location) ?: return null
            return before.takeIf { it.encoding == Encoding.HEAP_RELATIVE }?.copy(encoding = Encoding.OBJECT_HEADER)
        }
        if (insn.op == "lea") {
            val mem = memory(src) ?: return null
            if (mem.base == "r14" && mem.index == null) {
                return Pointer(setOf(Origin.ImageObject(mem.offset)), Encoding.ADDRESS)
            }
            if (mem.base == "r14" && mem.index != null && mem.scale == 8 && mem.offset == 0L) {
                val before = pointer(insn.address, Location.Register(mem.index)) ?: return null
                return before.takeIf { it.encoding == Encoding.COMPRESSED_REFERENCE }?.copy(encoding = Encoding.ADDRESS)
            }
            if (mem.index == null && mem.offset == 0L) return pointer(insn.address, Location.Register(mem.base))
        }
        return null
    }

    fun region(starts: Set<Long>, end: Long): Set<Long> {
        val seen = HashSet<Long>()
        val todo = ArrayDeque<Long>()
        todo.addAll(starts)
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (!seen.add(address) || address == end) continue
            todo.addAll(successors[address].orEmpty())
        }
        return seen
    }

    /**
     * Latest full-width writes on every path since an allocation. The caller must separately
     * prove allocation equivalence, alias safety and the lifetime of the stored values.
     */
    fun fieldWrites(before: Long, objectPointer: Pointer, offset: Long, bytes: Int, births: Set<Long>): Writes {
        val allowed = region(births, before)
        val found = linkedSetOf<Long>()
        val missing = linkedSetOf<Long>()
        val seen = HashSet<Long>()
        val todo = ArrayDeque<Long>()
        todo.addAll(predecessors[before].orEmpty())
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (address !in allowed || !seen.add(address)) continue
            val insn = instructions.getValue(address)
            val dest = memory(insn.args.firstOrNull().orEmpty())
            if (insn.op in setOf("mov", "movsd", "movss", "movq", "movd", "vmovsd", "vmovss") && dest != null) {
                val base = pointer(address, Location.Register(dest.base))
                if (base == objectPointer) {
                    if (dest.index != null) { missing.add(address); continue }
                    if (dest.offset < offset + bytes && offset < dest.offset + dest.bytes) {
                        if (dest.offset == offset && dest.bytes == bytes) found.add(address) else missing.add(address)
                        continue
                    }
                }
            }
            if (address in births) { missing.add(address); continue }
            val previous = predecessors.getValue(address)
            if (previous.isEmpty()) missing.add(address) else todo.addAll(previous)
        }
        return Writes(found, missing)
    }

    /** Follow the actual reference location backwards across each incoming edge.
     * A union of allocation origins is not an alias proof: two phis can contain
     * the same objects in opposite branches. Only copies on this path, or equal
     * singleton origins at a store, establish receiver identity. Allocation and
     * escape/alias safety remain obligations of the caller, as for fieldWrites.
     */
    fun fieldWritesAt(before: Long, location: Location, offset: Long, bytes: Int, births: Set<Long>): Writes {
        val root = pointer(before, location)
        if (root?.encoding != Encoding.ADDRESS || root.origins.isEmpty() || bytes <= 0 || births.isEmpty())
            return Writes(emptySet(), setOf(before))
        data class Step(val address: Long, val successor: Long, val location: Location)
        val found = linkedSetOf<Long>()
        val missing = linkedSetOf<Long>()
        val seen = hashSetOf<Step>()
        val todo = ArrayDeque<Step>()
        predecessors[before].orEmpty().forEach { todo.add(Step(it, before, location)) }
        if (todo.isEmpty()) missing.add(before)
        while (todo.isNotEmpty()) {
            val step = todo.removeLast()
            if (!seen.add(step)) continue
            if (seen.size > instructions.size * 16L) { missing.add(step.address); break }
            val (address, successor, current) = step
            val insn = instructions.getValue(address)
            if (successor in exceptionTargets[address].orEmpty()) { missing.add(address); continue }
            val destination = insn.args.firstOrNull().orEmpty()
            val dest = memory(destination)
            if (insn.op in setOf("mov", "movsd", "movss", "movq", "movd", "vmovsd", "vmovss") && dest != null) {
                val baseLocation = Location.Register(dest.base)
                val base = pointer(address, baseLocation)
                val value = pointer(address, current)
                val same = current == baseLocation || base?.encoding == Encoding.ADDRESS &&
                    base.origins.size == 1 && base == value
                if (same) {
                    if (dest.index != null) { missing.add(address); continue }
                    if (dest.offset < offset + bytes && offset < dest.offset + dest.bytes) {
                        if (dest.offset == offset && dest.bytes == bytes) found.add(address) else missing.add(address)
                        continue
                    }
                } else if (base != null && value != null && base.origins.any { it in value.origins } &&
                    (dest.index != null || dest.offset < offset + bytes && offset < dest.offset + dest.bytes)) {
                    // An ambiguous overwrite cannot be skipped in favour of an
                    // older, apparently matching initialization.
                    missing.add(address); continue
                }
            }
            if (address in births) { missing.add(address); continue }
            var previousLocation = current
            if (writes(insn, current)) {
                val source = insn.args.lastOrNull().orEmpty()
                val targetLocation = register(destination) ?: stack(destination)
                val sourceLocation = register(source) ?: stack(source)
                fun wide(text: String, loc: Location?): Boolean = when (loc) {
                    is Location.Register -> text == loc.name
                    is Location.Stack -> loc.bytes == 8
                    else -> false
                }
                if (insn.op != "mov" || targetLocation != current ||
                    !wide(destination, targetLocation) || !wide(source, sourceLocation)) {
                    missing.add(address); continue
                }
                previousLocation = sourceLocation!!
            }
            val previous = predecessors.getValue(address)
            if (previous.isEmpty()) missing.add(address)
            else previous.forEach { todo.add(Step(it, address, previousLocation)) }
        }
        return Writes(found, missing)
    }
}
