package io.vlinx.image.analyzer.ir1.analysis

/** Copy provenance and modulo-32-bit affine expressions for native integer values.
 * Equality is useful only within a separately established acyclic value lifetime.
 */
internal class NativeScalarFlow(private val flow: NativeValueFlow) {
    data class Definition(val address: Long, val location: NativeValueFlow.Location)
    data class Atom(val address: Long, val location: NativeValueFlow.Location, val alternatives: Set<Definition> = emptySet())
    data class Value(val atom: Atom?, val offset: Int)
    private val active = HashSet<Pair<Long, NativeValueFlow.Location>>()
    private val memo = HashMap<Pair<Long, NativeValueFlow.Location>, Value?>()

    private val arm64 = flow.abi.isAarch64

    /** Chase copies as a graph, so a loop phi does not depend on recursive visitation order. */
    private fun roots(before: Long, location: NativeValueFlow.Location, wide: Boolean = false): Set<Definition>? {
        val found = linkedSetOf<Definition>()
        val seen = HashSet<Pair<Long, NativeValueFlow.Location>>()
        val todo = ArrayDeque<Pair<Long, NativeValueFlow.Location>>()
        todo.add(before to location)
        val returnLocs = setOf(NativeValueFlow.Location.Register(flow.abi.intReturnReg), NativeValueFlow.Location.Register(flow.abi.fpReturnReg))
        while (todo.isNotEmpty()) {
            val key = todo.removeLast()
            if (!seen.add(key)) continue
            for (address in flow.reaching(key.first, key.second)) {
                val insn = flow.instructions[address] ?: return null
                if (arm64) {
                    val copySrc = arm64CopySource(insn, key.second, wide)
                    if (copySrc != null) {
                        val knownStack = copySrc !is NativeValueFlow.Location.Stack || flow.reaching(address, copySrc).all { stored ->
                            val store = flow.instructions[stored]
                            store != null && copySrc in store.stackTargets
                        }
                        if (knownStack) { todo.add(address to copySrc); continue }
                    }
                    if (NativeValueFlow.isCall(insn) && key.second !in returnLocs) return null
                    found.add(Definition(address, key.second))
                    continue
                }
                if (key.second is NativeValueFlow.Location.Stack && NativeValueFlow.stack(insn.args[0]) != key.second) return null
                val dest = NativeValueFlow.register(insn.args[0])
                if (dest != null && !isFullScalarRegister(insn.args[0])) return null
                val source = NativeValueFlow.register(insn.args.last()) ?: NativeValueFlow.stack(insn.args.last())
                val copiesWidth = !wide || (insn.op !in setOf("movd", "vmovd", "movss", "vmovss") &&
                    (dest == null || insn.args[0] == dest.name) &&
                    (source !is NativeValueFlow.Location.Register || insn.args.last() == source.name) &&
                    (source !is NativeValueFlow.Location.Stack || source.bytes == 8) &&
                    (key.second !is NativeValueFlow.Location.Stack || (key.second as NativeValueFlow.Location.Stack).bytes == 8))
                val knownStack = source !is NativeValueFlow.Location.Stack || flow.reaching(address, source).all { stored ->
                    val store = flow.instructions[stored]
                    store != null && NativeValueFlow.stack(store.args[0]) == source
                }
                if ((insn.op in COPY_OPS || !wide && insn.op == "movsxd") && source != null && copiesWidth && knownStack) {
                    todo.add(address to source)
                } else {
                    val target = dest ?: NativeValueFlow.stack(insn.args[0]) ?: key.second
                    if (insn.op == "call" && key.second !in returnLocs) return null
                    found.add(Definition(address, target))
                }
            }
        }
        return found.takeIf { it.isNotEmpty() }
    }

    private fun arm64CopySource(insn: NativeValueFlow.Instruction, target: NativeValueFlow.Location, wide: Boolean): NativeValueFlow.Location? = when (target) {
        is NativeValueFlow.Location.Register -> when {
            insn.op == "mov" && insn.args.size == 2 && NativeValueFlow.register(insn.args[0], true) == target -> {
                val src = NativeValueFlow.register(insn.args[1], true)
                if (src == null || (wide && (insn.args[0] != target.name || insn.args[1] != src.name))) null else src
            }
            insn.op in setOf("ldr", "ldur") && insn.args.size == 2 && NativeValueFlow.register(insn.args[0], true) == target -> {
                val w = NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])
                if (wide && w != 8) null else NativeValueFlow.stack(insn.args[1], true, w)
            }
            insn.op in setOf("ldp", "ldnp") && insn.args.size == 3 -> {
                val w = NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])
                if (wide && w != 8) null else {
                    val base = NativeValueFlow.stack(insn.args[2], true, w)
                    when {
                        base == null -> null
                        NativeValueFlow.register(insn.args[0], true) == target -> base
                        NativeValueFlow.register(insn.args[1], true) == target -> NativeValueFlow.Location.Stack(base.offset + w, w)
                        else -> null
                    }
                }
            }
            else -> null
        }
        is NativeValueFlow.Location.Stack -> if (wide && target.bytes != 8) null else when {
            insn.op in setOf("str", "stur") && insn.args.size == 2 &&
                NativeValueFlow.stack(insn.args[1], true, NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])) == target ->
                NativeValueFlow.register(insn.args[0], true)
            insn.op in setOf("stp", "stnp") && insn.args.size == 3 -> {
                val w = NativeValueFlow.arm64AccessWidth(insn.op, insn.args[0])
                val base = NativeValueFlow.stack(insn.args[2], true, w)
                when {
                    base == null -> null
                    base == target -> NativeValueFlow.register(insn.args[0], true)
                    NativeValueFlow.Location.Stack(base.offset + w, w) == target -> NativeValueFlow.register(insn.args[1], true)
                    else -> null
                }
            }
            else -> null
        }
    }

    fun sameBits(first: Long, firstOperand: String, second: Long, secondOperand: String): Boolean {
        val a = NativeValueFlow.register(firstOperand, arm64) ?: NativeValueFlow.stack(firstOperand, arm64, 8) ?: return false
        val b = NativeValueFlow.register(secondOperand, arm64) ?: NativeValueFlow.stack(secondOperand, arm64, 8) ?: return false
        val firstRoots = roots(first, a, true) ?: return false
        return firstRoots == roots(second, b, true)
    }

    /** Exact full-word producers after following width-preserving copies. */
    fun wordDefinitions(before: Long, operand: String): Set<Definition>? {
        val location = NativeValueFlow.register(operand, arm64) ?: NativeValueFlow.stack(operand, arm64, 8) ?: return null
        return roots(before, location, true)
    }

    fun value(before: Long, operand: String): Value? {
        NativeValueFlow.number(operand)?.let { return Value(null, it.toInt()) }
        val location = NativeValueFlow.register(operand, arm64) ?: NativeValueFlow.stack(operand, arm64, 8) ?: return null
        return value(before, location)
    }

    fun value(before: Long, location: NativeValueFlow.Location): Value? {
        val key = before to location
        if (memo.containsKey(key)) return memo[key]
        val definitions = roots(before, location) ?: return null
        val phi = Value(Atom(definitions.minOf { it.address }, NativeValueFlow.Location.Register("phi"), definitions), 0)
        if (definitions.size > 1 || !active.add(key)) return phi
        val def = definitions.single()
        val result = definition(flow.instructions.getValue(def.address), def.location)
        active.remove(key)
        memo[key] = result
        return result
    }

    private fun definition(insn: NativeValueFlow.Instruction, location: NativeValueFlow.Location): Value? {
        val src = insn.args.lastOrNull() ?: return null
        if (insn.op in COPY_OPS) {
            NativeValueFlow.number(src)?.let { return Value(null, it.toInt()) }
            return Value(Atom(insn.address, location), 0)
        }
        if (insn.op == "xor" && insn.args[0] == src) return Value(null, 0)
        if (insn.op == "inc" || insn.op == "dec") {
            val previous = value(insn.address, location) ?: return null
            return previous.copy(offset = previous.offset + if (insn.op == "inc") 1 else -1)
        }
        if (insn.op == "add" || insn.op == "sub") {
            val constant = NativeValueFlow.number(src)?.toInt()
            if (constant != null) {
                val previous = value(insn.address, location) ?: return null
                return previous.copy(offset = previous.offset + if (insn.op == "add") constant else -constant)
            }
        }
        if (insn.op == "lea") {
            val mem = NativeValueFlow.memory(src) ?: return null
            if (mem.index != null) return Value(Atom(insn.address, location), 0)
            val base = value(insn.address, NativeValueFlow.Location.Register(mem.base)) ?: return null
            return base.copy(offset = base.offset + mem.offset.toInt())
        }
        return Value(Atom(insn.address, location), 0)
    }

    private fun isFullScalarRegister(text: String): Boolean =
        text.matches(Regex("(?:r(?:[abcd]x|[sb]p|[sd]i|[89]|1[0-5])|e(?:[abcd]x|[sb]p|[sd]i)|r(?:[89]|1[0-5])d|xmm[0-9]+)"))

    companion object {
        private val COPY_OPS = setOf("mov", "movabs", "movsd", "movss", "movq", "movd", "movapd", "movaps",
            "vmovsd", "vmovss", "vmovq", "vmovd", "vmovapd", "vmovaps")
    }
}
