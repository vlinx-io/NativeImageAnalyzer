package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.codegen.PlatformClassConstants
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame

/** A scalar-replaced default Random whose single nextInt result is stored in
 * an int array on every state update. Constants come from bootstrap bytecode.
 * Multiple streams, unrolled updates, escaping state and extra uses stay unknown.
 */
internal class NativeRandomStream(
    private val flow: NativeValueFlow,
    private val constants: Constants,
    private val frames: (Long) -> List<ResolvedInlineFrame>,
    private val callName: (Long) -> String?,
    private val arrayType: (Long, NativeValueFlow.Location) -> String?
) {
    data class Constants(val multiplier: Long, val addend: Long, val mask: Long, val seedFactor: Long)
    data class Proof(val constructorHeader: Long, val constructorExit: Long, val constructorBody: Set<Long>,
                     val store: Long, val valueInstructions: Set<Long>, val seedMix: Long, val clockOperand: String)

    companion object {
        fun bootstrapConstants(): Constants? { return Constants(
            PlatformClassConstants.longField("java.util.Random", "multiplier") ?: return null,
            PlatformClassConstants.longField("java.util.Random", "addend") ?: return null,
            PlatformClassConstants.longField("java.util.Random", "mask") ?: return null,
            PlatformClassConstants.longLiterals("java.util.Random", "seedUniquifier", "()J")?.singleOrNull() ?: return null)
        }

        fun defaultConstructor(stack: List<ResolvedInlineFrame>): Boolean {
            val at = stack.indexOfFirst { it.className == "java.util.Random" && it.methodName == "<init>" }
            if (at < 0) return false
            val line = stack[at].sourceLineNumber
            if (line <= 0) return false
            val shape = PlatformMethodLines.methods("java.util.Random").filter {
                it.name == "<init>" && line in it.lines
            }.singleOrNull() ?: return false
            if (shape.descriptor != "()V" || !shape.isPublic) return false
            val parents = stack.drop(at + 1).dropLast(1)
            return parents.size == 1 && parents.single().className == "com.oracle.svm.core.code.FactoryMethodHolder" &&
                parents.single().methodName.startsWith("Random_constructor_")
        }
    }

    // The poll slow-path saves all live registers; ordinary Java calls do not.
    // Keep the original instructions for CFG, side-effect and metadata checks.
    private val scalar = NativeScalarFlow(NativeValueFlow.create(flow.instructions.values.map { insn ->
        if (insn.op == "call" && io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isPreservingSafepoint(
                NativeValueFlow.number(insn.args.first())?.let(callName)))
            insn.copy(mnemonic = "nop", operands = "") else insn
    }, exceptionTargets = flow.exceptionTargets, terminatingCalls = flow.terminatingCalls) ?: flow)
    private fun definitions(at: Long, operand: String) = scalar.wordDefinitions(at, operand)?.map { it.address }?.toSet()
    private fun producer(at: Long, operand: String): NativeValueFlow.Instruction? =
        definitions(at, operand)?.singleOrNull()?.let(flow.instructions::get)
    private fun constant(at: Long, operand: String): Long? {
        NativeValueFlow.number(operand)?.let { return it }
        val values = definitions(at, operand)?.map { address ->
            val insn = flow.instructions[address] ?: return null
            if (insn.op !in setOf("mov", "movabs") || NativeScalarEntry.width(insn.args.first()) != 8) return null
            NativeValueFlow.number(insn.args.last()) ?: return null
        } ?: return null
        return values.distinct().singleOrNull()
    }
    private fun wordDestination(insn: NativeValueFlow.Instruction) =
        NativeScalarEntry.width(insn.args.firstOrNull().orEmpty()) == 8

    private fun reachable(start: Long, stop: Long? = null, reverse: Boolean = false): Set<Long> {
        val found = linkedSetOf<Long>(); val todo = ArrayDeque<Long>(); todo.add(start)
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at == stop || !found.add(at)) continue
            todo.addAll((if (reverse) flow.predecessors else flow.successors)[at].orEmpty())
        }
        return found
    }

    private data class Update(val mask: NativeValueFlow.Instruction, val add: NativeValueFlow.Instruction,
                              val multiply: NativeValueFlow.Instruction, val initial: NativeValueFlow.Instruction)

    private fun update(at: Long, operand: String): Update? {
        val mask = producer(at, operand)?.takeIf { it.op == "and" && wordDestination(it) &&
            constant(it.address, it.args.last()) == constants.mask } ?: return null
        val add = producer(mask.address, mask.args.first())?.takeIf { it.op == "lea" && wordDestination(it) } ?: return null
        val memory = NativeValueFlow.memory(add.args.last())?.takeIf { it.index == null && it.offset == constants.addend } ?: return null
        val multiply = producer(add.address, memory.base)?.takeIf { it.op == "imul" && wordDestination(it) &&
            it.args.size == 2 && constant(it.address, it.args.last()) == constants.multiplier } ?: return null
        val inputs = definitions(multiply.address, multiply.args.first()) ?: return null
        if (inputs.size != 2 || mask.address !in inputs) return null
        val initial = flow.instructions[(inputs - mask.address).single()]?.takeIf { it.op == "and" && wordDestination(it) &&
            constant(it.address, it.args.last()) == constants.mask } ?: return null
        return Update(mask, add, multiply, initial)
    }

    private data class Constructor(val header: Long, val exit: Long, val body: Set<Long>,
                                   val seedMix: Long, val clockOperand: String)

    private fun constructor(initial: NativeValueFlow.Instruction): Constructor? {
        val scramble = producer(initial.address, initial.args.first())?.takeIf { it.op == "xor" && wordDestination(it) &&
            constant(it.address, it.args.last()) == constants.multiplier } ?: return null
        val seedMix = producer(scramble.address, scramble.args.first())?.takeIf { it.op == "xor" && wordDestination(it) } ?: return null
        val seed = seedMix.args.mapNotNull { operand -> producer(seedMix.address, operand)?.takeIf {
            it.op == "imul" && wordDestination(it) && it.args.size == 2 && constant(it.address, it.args.last()) == constants.seedFactor
        } }.singleOrNull() ?: return null
        val body = reachable(seed.address).intersect(reachable(seed.address, reverse = true))
        if (body.size !in 4..64) return null
        val entries = body.filter { at -> flow.predecessors[at].orEmpty().any { it !in body } }
        val header = entries.singleOrNull() ?: return null
        val exits = body.flatMap { flow.successors[it].orEmpty() - body }.toSet()
        val exit = exits.singleOrNull() ?: return null
        val cas = body.map(flow.instructions::getValue).filter { it.op == "lock cmpxchg" }.singleOrNull() ?: return null
        val target = NativeValueFlow.memory(cas.args.first())?.takeIf { it.base == "r14" && it.index == null && it.bytes == 8 } ?: return null
        if (producer(cas.address, cas.args.last())?.address != seed.address) return null
        val old = producer(cas.address, "rax")?.takeIf { it.op == "mov" && wordDestination(it) &&
            NativeValueFlow.memory(it.args.last()) == target } ?: return null
        if (producer(seed.address, seed.args.first())?.address != old.address) return null
        val branch = flow.instructions[cas.address + cas.size] ?: return null
        val succeeds = when (branch.op) {
            "je", "jz" -> NativeValueFlow.number(branch.args.first()) == exit
            "jne", "jnz" -> branch.address + branch.size == exit
            else -> false
        }
        if (!succeeds) return null
        var metadata = false
        for (at in body) {
            val insn = flow.instructions.getValue(at)
            when {
                insn == cas || insn == seed || insn.op == "nop" || insn.op.startsWith("j") -> Unit
                insn.op == "mov" -> {
                    if (NativeValueFlow.memory(insn.args.first()) != null || !wordDestination(insn)) return null
                    if (NativeValueFlow.memory(insn.args.last()) != null && insn != old) return null
                }
                insn.op == "sub" && NativeValueFlow.memory(insn.args.first())?.base == "r15" -> Unit
                insn.op == "call" -> {
                    val name = NativeValueFlow.number(insn.args.first())?.let(callName)
                    if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isPreservingSafepoint(name)) return null
                    val stack = frames(insn.address + insn.size)
                    if (!defaultConstructor(stack) || stack.none { it.className == "java.util.Random" && it.methodName == "seedUniquifier" }) return null
                    metadata = true
                }
                else -> return null
            }
        }
        if (!metadata) return null
        val bypass = reachable(flow.instructions.keys.minOrNull()!!, header)
        if (flow.instructions.values.any { it.op == "ret" && it.address in bypass }) return null
        val clockOperand = seedMix.args.filter { producer(seedMix.address, it)?.address != seed.address }.singleOrNull() ?: return null
        return Constructor(header, exit, body, seedMix.address, clockOperand)
    }

    /** Additional boundary checks before replacing the constructor with its
     * public no-argument API. The recurrence proof alone does not authorize it.
     * Clock initialization may have several native calls and cold branches;
     * every call must belong to System.nanoTime inside this default constructor.
     */
    fun hasDefaultConstructorBoundary(proof: Proof): Boolean {
        val region = reachable(proof.constructorExit, proof.seedMix)
        val clockCalls = linkedSetOf<Long>()
        for (at in region) {
            val insn = flow.instructions.getValue(at)
            if (insn.op != "call" || at in flow.terminatingCalls) continue
            val stack = frames(at + insn.size)
            if (!defaultConstructor(stack) || stack.none {
                    it.className == "java.lang.System" && it.methodName == "nanoTime"
                }) return false
            clockCalls.add(at)
        }
        if (clockCalls.isEmpty()) return false
        val roots = definitions(proof.seedMix, proof.clockOperand) ?: return false
        if (roots.any { it !in region }) return false
        val withoutClock = linkedSetOf<Long>()
        val todo = ArrayDeque<Long>(); todo.add(proof.constructorExit)
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at in clockCalls || !withoutClock.add(at)) continue
            todo.addAll(flow.successors[at].orEmpty())
        }
        return proof.seedMix !in withoutClock && flow.instructions.values.none {
            it.op == "ret" && it.address in withoutClock
        }
    }

    fun prove(): Proof? {
        if (constants.mask <= 0 || constants.mask and (constants.mask + 1) != 0L) return null
        val shiftBits = java.lang.Long.bitCount(constants.mask) - Int.SIZE_BITS
        if (shiftBits !in 1..63) return null
        val matches = ArrayList<Proof>()
        for (store in flow.instructions.values) {
            if (store.op != "mov" || store.args.size != 2) continue
            val memory = NativeValueFlow.memory(store.args.first()) ?: continue
            if (memory.bytes != 4 || memory.offset < 8 || memory.index == null || memory.scale != 4) continue
            if (arrayType(store.address, NativeValueFlow.Location.Register(memory.base)) != "[I") continue
            val source = NativeValueFlow.register(store.args.last()) ?: continue
            val shift = producer(store.address, source.name)?.takeIf { it.op == "shr" && wordDestination(it) &&
                constant(it.address, it.args.last()) == shiftBits.toLong() } ?: continue
            val update = update(shift.address, shift.args.first()) ?: continue
            val constructor = constructor(update.initial) ?: continue
            // Every update must emit exactly this output before a normal return
            // or the next update. Runtime exception exits have no continuation.
            val bypass = flow.successors[update.mask.address].orEmpty().flatMap { reachable(it, store.address) }.toSet()
            if (update.mask.address in bypass || flow.instructions.values.any { it.op == "ret" && it.address in bypass }) continue
            // The converse matters too: revisiting the store without another
            // update would repeat the same native value, whereas nextInt()
            // would advance the Java generator again.
            if (flow.successors[store.address].orEmpty().any {
                    store.address in reachable(it, update.mask.address)
                }) continue
            val values = setOf(update.mask.address, update.add.address, update.multiply.address, update.initial.address, shift.address)
            val copies = exclusiveCopies(values, store.address) ?: continue
            if (!discardableFlags(values)) continue
            val afterInitialization = reachable(update.initial.address)
            if (afterInitialization.any { at -> flow.instructions[at]?.let { it.op == "call" && at !in flow.terminatingCalls &&
                    NativeValueFlow.number(it.args.first())?.let(callName)?.let(NativeTailSafepoint::isPreservingStub) != true } == true }) continue
            if (afterInitialization.any { at -> flow.instructions[at]?.let { insn ->
                    if (!insn.op.startsWith("j")) false else {
                        val target = NativeValueFlow.number(insn.args.first())
                        target !in flow.instructions && target?.let(callName)?.let(NativeAllocationTypes::runtimeExit) == null
                    }
                } == true }) continue
            matches.add(Proof(constructor.header, constructor.exit, constructor.body, store.address, values + copies,
                constructor.seedMix, constructor.clockOperand))
        }
        return matches.singleOrNull()
    }

    /** Register liveness alone misses flags. Until an unconsumed instruction
     * overwrites all arithmetic flags, no conditional branch/move/set or carry
     * consumer may observe the removed AND/IMUL/SHR. INC/DEC do not kill CF.
     */
    private fun discardableFlags(removed: Set<Long>): Boolean {
        val fullWriters = setOf("cmp", "test", "add", "sub", "and", "or", "xor", "neg")
        for (at in removed) {
            if (flow.instructions.getValue(at).op !in setOf("and", "imul", "shr")) continue
            val seen = HashSet<Long>(); val todo = ArrayDeque<Long>()
            todo.addAll(flow.successors[at].orEmpty())
            while (todo.isNotEmpty()) {
                val next = todo.removeLast()
                if (!seen.add(next)) continue
                val insn = flow.instructions.getValue(next)
                if (next !in removed && insn.op in fullWriters || insn.op == "ret") continue
                if (insn.op.startsWith("j") && insn.op != "jmp" ||
                    insn.op.startsWith("cmov") || insn.op.startsWith("set") ||
                    insn.op in setOf("adc", "sbb", "rcl", "rcr", "lahf", "pushfq", "call")) return false
                todo.addAll(flow.successors[next].orEmpty())
            }
        }
        return true
    }

    private fun exclusiveCopies(values: Set<Long>, store: Long): Set<Long>? {
        val copies = linkedSetOf<Long>()
        for (insn in flow.instructions.values) {
            if (insn.address in values || insn.address == store || insn.op == "nop") continue
            // RET has an implicit ABI value use, which the machine instruction
            // read set does not describe. State returned through RAX escapes.
            if ((insn.op == "ret" || insn.op.startsWith("j") &&
                    NativeValueFlow.number(insn.args.first()) !in flow.instructions) &&
                definitions(insn.address, "rax")?.any { it in values } == true) return null
            val effects = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return null
            val reads = effects.reads.toMutableSet()
            val destination = NativeValueFlow.register(insn.args.firstOrNull().orEmpty())?.name
            if (destination != null && insn.op !in setOf("mov", "movabs", "lea", "pop", "call")) reads.add(destination)
            for (register in reads) {
                if (definitions(insn.address, register)?.any { it in values } != true) continue
                if (insn.op != "mov" || !wordDestination(insn) || NativeScalarEntry.width(insn.args.last()) != 8) return null
                copies.add(insn.address)
            }
        }
        return copies
    }
}
