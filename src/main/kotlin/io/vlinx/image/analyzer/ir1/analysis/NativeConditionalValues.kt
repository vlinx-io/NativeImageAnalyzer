package io.vlinx.image.analyzer.ir1.analysis

/** Integer conditional values resolved from native reaching definitions, never
 * from the last path visited by the structured IR builder. Unknown inputs,
 * partial writes and cyclic values deliberately have no summary. */
internal class NativeConditionalValues(private val flow: NativeValueFlow, private val integerCall: (Long) -> Boolean, private val mainArgumentLength: Boolean = false) {
    sealed interface Value {
        data class Constant(val value: Int) : Value
        data class WideConstant(val value: Long) : Value
        data class Call(val address: Long) : Value
        data object ArgumentLength : Value
        data class Operation(val operation: String, val arguments: List<Value>, val bytes: Int = 4) : Value
        data class Division(val address: Long, val remainder: Boolean, val numerator: Value, val divisor: Value) : Value
        data class Join(val definitions: Map<Long, Value>, val bytes: Int = 4) : Value
        data class Select(val address: Long, val equal: Boolean, val left: Value, val right: Value, val yes: Value, val no: Value, val comparison: String? = null) : Value
    }
    private val active = HashSet<Pair<Long, NativeValueFlow.Location>>()
    private val memo = HashMap<Pair<Long, NativeValueFlow.Location>, Value?>()
    private val wideActive = HashSet<Pair<Long, NativeValueFlow.Location>>()
    private val wideMemo = HashMap<Pair<Long, NativeValueFlow.Location>, Value?>()
    private val following = HashMap<Long, Set<Long>>()

    /** Acyclic value expressions must not replace a loop phi. Such phis are
     * lowered separately with entry and back-edge assignments. */
    fun nonCyclicValue(before: Long, operand: String): Value? {
        val result = value(before, operand) ?: return null
        return result.takeUnless { root -> anyValue(root) { node ->
            node is Value.Join && node.definitions.keys.any { at -> at in following.getOrPut(before) {
                val seen = linkedSetOf<Long>(); val todo = ArrayDeque<Long>()
                todo.addAll(flow.successors[before].orEmpty())
                while (todo.isNotEmpty()) {
                    val next = todo.removeLast()
                    if (seen.add(next)) todo.addAll(flow.successors[next].orEmpty())
                }
                seen
            } }
        } }
    }

    /** A conditional move feeds an actual branch comparison. All value sources
     * must be proved by the same reaching-definition rules used for lowering. */
    fun controlsBranch(): Boolean = flow.instructions.values.any { compare ->
        compare.op in setOf("cmp", "test") &&
            flow.successors[compare.address]?.singleOrNull()?.let(flow.instructions::get)?.op?.let {
                it.startsWith("j") && it != "jmp"
            } == true && compare.args.any { operand ->
                value(compare.address, operand)?.let(::hasSelect) == true
            }
    }

    fun needsScalarMerges(): Boolean = flow.instructions.values.any { i ->
        i.args.any { operand -> nonCyclicValue(i.address, operand)?.let { hasJoin(it) && hasCall(it) } == true }
    }

    /** A truncated ordinary tail is needed by a proved integer merge. Runtime
     * allocation/dispatch tails with unknown inputs do not satisfy this proof. */
    fun needsScalarMergesBeyond(end: Long): Boolean {
        fun outside(address: Long): Boolean = flow.instructions[address]?.let { it.address + it.size > end } == true
        fun cutDefinitionBlock(address: Long): Boolean {
            var at = address
            while (true) {
                val i = flow.instructions[at] ?: return false
                if (outside(at)) return true
                // A complete definition with its outgoing jump cut off still
                // loses the incoming edge of the merge in the structured CFG.
                if (i.op.startsWith("j") || i.op in setOf("ret", "ud2", "int3", "hlt") ||
                    i.op == "call" && at != address) return false
                at += i.size
            }
        }
        fun missing(value: Value): Boolean = anyValue(value) { node -> when (node) {
            is Value.Join -> node.definitions.keys.any(::cutDefinitionBlock)
            is Value.Select -> outside(node.address)
            is Value.Division -> outside(node.address)
            is Value.Call -> outside(node.address)
            else -> false
        } }
        return flow.instructions.values.any { i -> i.args.any { operand ->
            nonCyclicValue(i.address, operand)?.let { hasJoin(it) && hasCall(it) && missing(it) } == true
        } }
    }

    private fun low(operand: String): String? {
        val reg = NativeValueFlow.register(operand)?.name ?: return null
        return if (reg in setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp")) "e" + reg.drop(1)
            else if (reg.matches(Regex("r(?:[89]|1[0-5])"))) reg + "d" else null
    }

    fun value(before: Long, operand: String): Value? {
        NativeValueFlow.number(operand)?.let { return Value.Constant(it.toInt()) }
        val register = NativeValueFlow.register(operand)
        val slot = NativeValueFlow.stack(operand)
        if (NativeScalarEntry.width(operand) == 8) return wideValue(before, operand)
        if (register != null && NativeScalarEntry.width(operand) != 4) return null
        if (register == null && slot?.bytes != 4) return null
        val location = register ?: slot ?: return null
        val key = before to location
        if (key in memo) return memo[key]
        if (!active.add(key)) return null
        val alternatives = linkedMapOf<Long, Value>()
        for (at in flow.reaching(before, location)) {
            val insn = flow.instructions[at]
            val result = insn?.let { definition(it, location) }
            if (result == null) { active.remove(key); memo[key] = null; return null }
            alternatives[at] = result
        }
        val result = unanimous(alternatives.values) ?: alternatives.takeIf { it.isNotEmpty() }?.let { Value.Join(it) }
        active.remove(key)
        memo[key] = result
        return result
    }

    private fun definition(i: NativeValueFlow.Instruction, location: NativeValueFlow.Location): Value? {
        if (i.op == "call") return if (location == NativeValueFlow.Location.Register("rax") && integerCall(i.address)) Value.Call(i.address) else null
        if (location is NativeValueFlow.Location.Stack) {
            if (i.op != "mov" || NativeValueFlow.stack(i.args[0]) != location || location.bytes != 4) return null
            return value(i.address,i.args[1])
        }
        if (i.op == "idiv" && NativeScalarEntry.width(i.args[0]) == 4 &&
            location in setOf(NativeValueFlow.Location.Register("rax"), NativeValueFlow.Location.Register("rdx"))) {
            val extension = flow.reaching(i.address, NativeValueFlow.Location.Register("rdx")).singleOrNull()?.let(flow.instructions::get)
            if (extension?.op != "cdq" || flow.reaching(extension.address, NativeValueFlow.Location.Register("rax")) !=
                flow.reaching(i.address, NativeValueFlow.Location.Register("rax"))) return null
            return Value.Division(i.address, location == NativeValueFlow.Location.Register("rdx"),
                value(i.address, "eax") ?: return null, value(i.address, i.args[0]) ?: return null)
        }
        // setcc 把 int 比较的结果写成 0/1(只写 8 位，随后由 movzx 取出)。
        if (i.op.startsWith("set") && location is NativeValueFlow.Location.Register) {
            val cc = mapOf("z" to "e", "nz" to "ne", "nge" to "l", "ng" to "le", "nle" to "g", "nl" to "ge",
                "c" to "b", "nae" to "b", "na" to "be", "nbe" to "a", "nb" to "ae", "nc" to "ae").let { aliases ->
                i.op.removePrefix("set").let { aliases[it] ?: it } }
            if (cc !in setOf("e", "ne", "l", "le", "g", "ge", "b", "be", "a", "ae")) return null
            val compare = flagsAt(i.address) ?: return null
            if (NativeScalarEntry.width(compare.args[0]) != 4 ||
                NativeValueFlow.number(compare.args[1]) == null && NativeScalarEntry.width(compare.args[1]) != 4) return null
            if (compare.op == "test" && cc in setOf("b", "ae", "a", "be")) return null
            var left = value(compare.address, compare.args[0]) ?: return null
            val right = if (compare.op == "test") {
                if (compare.args[0] != compare.args[1]) left = Value.Operation("and", listOf(left, value(compare.address, compare.args[1]) ?: return null))
                Value.Constant(0)
            } else value(compare.address, compare.args[1]) ?: return null
            return if (cc == "ne") Value.Select(i.address, true, left, right, Value.Constant(0), Value.Constant(1))
                else Value.Select(i.address, cc == "e", left, right, Value.Constant(1), Value.Constant(0), cc.takeUnless { it == "e" })
        }
        // movsx/movzx 从 8/16 位子寄存器取值：取对应 32 位寄存器的值再做截断扩展。
        if (i.op in setOf("movsx", "movzx") && NativeScalarEntry.width(i.args[0]) == 4) {
            val narrow = SUB_REGISTERS[i.args[1].trim()] ?: return null
            val inner = value(i.address, narrow.second) ?: return null
            if (i.op == "movzx" && inner is Value.Select && inner.yes is Value.Constant && inner.no is Value.Constant &&
                inner.yes.value in 0..1 && inner.no.value in 0..1 && inner.yes.value != inner.no.value) return inner
            val kind = when {
                i.op == "movsx" && narrow.first == 1 -> "narrowByte"
                i.op == "movsx" -> "narrowShort"
                narrow.first == 1 -> "narrowUbyte"
                else -> "narrowChar"
            }
            return Value.Operation(kind, listOf(inner))
        }
        if (NativeScalarEntry.width(i.args[0]) == 8)
            return wideDefinition(i, location)?.let { Value.Operation("truncate", listOf(it)) }
        if (NativeScalarEntry.width(i.args[0]) != 4) return null
        return when (i.op) {
            "mov" -> {
                val m = NativeValueFlow.memory(i.args[1])
                if (mainArgumentLength && m != null && m.bytes == 4 && m.offset == 4L && m.index == null &&
                    NativeScalarEntry.register(flow, i.address, m.base, 8) == "rdi") Value.ArgumentLength
                else value(i.address, i.args[1])
            }
            "xor", "add", "sub", "and", "or", "imul", "shl", "shr", "sar" -> {
                if (i.op == "xor" && i.args[0] == i.args[1]) Value.Constant(0) else {
                    if (i.args.size !in 2..3 || i.args.size == 3 && i.op != "imul") return null
                    val a = value(i.address, i.args[if (i.args.size == 3) 1 else 0]) ?: return null
                    val b = value(i.address, i.args.last()) ?: return null
                    Value.Operation(i.op, listOf(a, b))
                }
            }
            "neg", "not", "inc", "dec" -> value(i.address, i.args[0])?.let { Value.Operation(i.op, listOf(it)) }
            "lea" -> {
                val m = NativeValueFlow.memory(i.args[1]) ?: return null
                var base = value(i.address, low(m.base) ?: return null) ?: return null
                if (m.index != null) {
                    val index = value(i.address, low(m.index) ?: return null) ?: return null
                    base = Value.Operation("add", listOf(base, Value.Operation("imul", listOf(index, Value.Constant(m.scale)))))
                }
                if (m.offset == 0L) base else Value.Operation("add", listOf(base, Value.Constant(m.offset.toInt())))
            }
            "cmove", "cmovz", "cmovne", "cmovnz", "cmovl", "cmovle", "cmovg", "cmovge", "cmovb", "cmovbe", "cmova", "cmovae" -> {
                val compare = flagsAt(i.address) ?: return null
                // The Java predicate below is an int comparison. A 32-bit
                // destination alone does not establish the width of its flags.
                if (NativeScalarEntry.width(compare.args[0]) != 4 ||
                    NativeValueFlow.number(compare.args[1]) == null && NativeScalarEntry.width(compare.args[1]) != 4) return null
                var left = value(compare.address, compare.args[0]) ?: return null
                val right = if (compare.op == "test") {
                    if (compare.args[0] != compare.args[1]) left = Value.Operation("and", listOf(left, value(compare.address, compare.args[1]) ?: return null))
                    Value.Constant(0)
                } else value(compare.address, compare.args[1]) ?: return null
                Value.Select(i.address, i.op in setOf("cmove", "cmovz"), left, right,
                    value(i.address, i.args[1]) ?: return null, value(i.address, i.args[0]) ?: return null,
                    i.op.removePrefix("cmov").takeUnless { it in setOf("e", "z", "ne", "nz") })
            }
            else -> null
        }
    }

    /** Keep widening and machine-word arithmetic explicit. In particular, a
     * signed widening followed by a word multiply/shift is not an int multiply. */
    private fun wideValue(before: Long, operand: String): Value? {
        NativeValueFlow.number(operand)?.let { return Value.WideConstant(it) }
        if (NativeScalarEntry.width(operand) != 8) return null
        val location = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return null
        val key = before to location
        if (key in wideMemo) return wideMemo[key]
        if (!wideActive.add(key)) return null
        // Every incoming definition must itself be a proved word value; several of
        // them form a word join (a long local), never a truncated int join.
        fun one(i: NativeValueFlow.Instruction): Value? =
            if (i.op != "call" && location is NativeValueFlow.Location.Register && NativeScalarEntry.width(i.args[0]) == 4)
                definition(i, location)?.let { Value.Operation("unsignedWiden", listOf(it), 8) }
            else wideDefinition(i, location)
        val reaching = flow.reaching(before, location)
        val result = if (reaching.size == 1) reaching.single().let(flow.instructions::get)?.let(::one) else run joined@{
            val alternatives = linkedMapOf<Long, Value>()
            for (at in reaching) alternatives[at] = flow.instructions[at]?.let(::one) ?: return@joined null
            unanimous(alternatives.values) ?: alternatives.takeIf { it.isNotEmpty() }?.let { Value.Join(it, 8) }
        }
        wideActive.remove(key)
        wideMemo[key] = result
        return result
    }

    private fun wideDefinition(i: NativeValueFlow.Instruction, location: NativeValueFlow.Location): Value? {
        if (i.op == "call" || NativeScalarEntry.width(i.args[0]) != 8) return null
        if (location is NativeValueFlow.Location.Stack && (i.op != "mov" || NativeValueFlow.stack(i.args[0]) != location)) return null
        return when (i.op) {
            "mov", "movabs" -> wideValue(i.address, i.args[1])
            "movsxd" -> if (NativeScalarEntry.width(i.args[1]) == 4)
                value(i.address, i.args[1])?.let { Value.Operation("signedWiden", listOf(it), 8) } else null
            // 64 位 lea 是整数加法(基址 + 变址*比例 + 偏移)；只有各项都是已证明的整数时成立。
            "lea" -> {
                val m = NativeValueFlow.memory(i.args[1]) ?: return null
                if (m.base == "rip") return null
                var sum = wideValue(i.address, m.base) ?: return null
                if (m.index != null) {
                    val index = wideValue(i.address, m.index) ?: return null
                    sum = Value.Operation("add", listOf(sum, if (m.scale == 1) index else Value.Operation("imul", listOf(index, Value.WideConstant(m.scale.toLong())), 8)), 8)
                }
                if (m.offset == 0L) sum else Value.Operation("add", listOf(sum, Value.WideConstant(m.offset)), 8)
            }
            "add", "sub", "imul", "and", "or", "xor", "shl", "shr", "sar" -> {
                if (i.args.size !in 2..3 || i.args.size == 3 && i.op != "imul") return null
                val first = wideValue(i.address, i.args[if (i.args.size == 3) 1 else 0]) ?: return null
                val second = wideValue(i.address, i.args.last()) ?: return null
                Value.Operation(i.op, listOf(first, second), 8)
            }
            else -> null
        }
    }

    private fun flagsAt(before: Long): NativeValueFlow.Instruction? {
        var at = before
        val seen = HashSet<Long>()
        while (seen.add(at)) {
            val previous = flow.predecessors[at]?.singleOrNull()?.let { flow.instructions[it] } ?: return null
            if (previous.op in setOf("cmp", "test")) return previous
            if (previous.op !in setOf("mov", "movabs", "lea", "nop", "movzx", "movsx", "movsxd") &&
                !previous.op.startsWith("set") && !previous.op.startsWith("cmov")) return null
            at = previous.address
        }
        return null
    }

    companion object {
        /** 8/16 位子寄存器 → (宽度, 对应的 32 位寄存器)。 */
        private val SUB_REGISTERS: Map<String, Pair<Int, String>> = buildMap {
            for ((name, low) in listOf("a" to "eax", "b" to "ebx", "c" to "ecx", "d" to "edx")) {
                put(name + "l", 1 to low); put(name + "x", 2 to low)
            }
            for ((name, low) in listOf("si" to "esi", "di" to "edi", "bp" to "ebp")) {
                put(name + "l", 1 to low); put(name, 2 to low)
            }
            for (n in 8..15) { put("r${n}b", 1 to "r${n}d"); put("r${n}w", 2 to "r${n}d") }
        }
        /** Structural equality with identity-pair memoization, without recursive
         * data-class hashing or repeatedly expanding shared subexpressions. */
        fun sameValue(left: Value, right: Value): Boolean {
            if (left === right) return true
            val seen = java.util.IdentityHashMap<Value, MutableSet<Value>>()
            val todo = ArrayDeque<Pair<Value, Value>>(); todo.add(left to right)
            while (todo.isNotEmpty()) {
                val (a, b) = todo.removeLast()
                if (a === b) continue
                if (!seen.getOrPut(a) { java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Value, Boolean>()) }.add(b)) continue
                when (a) {
                    is Value.Constant -> if (b !is Value.Constant || a.value != b.value) return false
                    is Value.WideConstant -> if (b !is Value.WideConstant || a.value != b.value) return false
                    is Value.Call -> if (b !is Value.Call || a.address != b.address) return false
                    Value.ArgumentLength -> return false
                    is Value.Operation -> {
                        if (b !is Value.Operation || a.operation != b.operation || a.bytes != b.bytes || a.arguments.size != b.arguments.size) return false
                        a.arguments.indices.forEach { todo.add(a.arguments[it] to b.arguments[it]) }
                    }
                    is Value.Join -> {
                        if (b !is Value.Join || a.bytes != b.bytes || a.definitions.keys != b.definitions.keys) return false
                        a.definitions.forEach { (at, value) -> todo.add(value to b.definitions.getValue(at)) }
                    }
                    is Value.Division -> {
                        if (b !is Value.Division || a.address != b.address || a.remainder != b.remainder) return false
                        todo.add(a.numerator to b.numerator); todo.add(a.divisor to b.divisor)
                    }
                    is Value.Select -> {
                        if (b !is Value.Select || a.address != b.address || a.equal != b.equal || a.comparison != b.comparison) return false
                        todo.add(a.left to b.left); todo.add(a.right to b.right)
                        todo.add(a.yes to b.yes); todo.add(a.no to b.no)
                    }
                }
            }
            return true
        }

        fun unanimous(values: Collection<Value>): Value? {
            val first = values.firstOrNull() ?: return null
            return first.takeIf { values.all { sameValue(first, it) } }
        }

        /** Values form a shared DAG. Structural hashing and recursive tree walks
         * can both expand it exponentially; these existence checks need each
         * object only once and do not depend on the path used to reach it. */
        fun anyValue(root: Value, predicate: (Value) -> Boolean): Boolean {
            val seen = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Value, Boolean>())
            val todo = ArrayDeque<Value>(); todo.add(root)
            while (todo.isNotEmpty()) {
                val value = todo.removeLast()
                if (!seen.add(value)) continue
                if (predicate(value)) return true
                when (value) {
                    is Value.Join -> todo.addAll(value.definitions.values)
                    is Value.Operation -> todo.addAll(value.arguments)
                    is Value.Division -> { todo.add(value.numerator); todo.add(value.divisor) }
                    is Value.Select -> { todo.add(value.left); todo.add(value.right); todo.add(value.yes); todo.add(value.no) }
                    else -> {}
                }
            }
            return false
        }
        fun hasSelect(value: Value): Boolean = anyValue(value) { it is Value.Select }
        fun hasJoin(value: Value): Boolean = anyValue(value) { it is Value.Join }
        fun hasCall(value: Value): Boolean = anyValue(value) { it is Value.Call }
    }
}
