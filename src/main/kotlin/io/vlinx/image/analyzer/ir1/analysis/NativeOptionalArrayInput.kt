package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

/** Recover an optional argument whose absent path was compiled directly into
 * the same implicit-exception block as a zero/null operand. No case body is
 * synthesized: the existing operation and handler remain responsible for it. */
internal class NativeOptionalArrayInput(private val flow: NativeValueFlow, private val callee: (Long) -> String?) {
    data class Proof(val guard: Long, val takeGood: Boolean, val read: Long, val parse: Long?, val index: Int)
    private val scalar = NativeScalarFlow(flow)
    private val frame = NativeStackFrame(flow)
    private fun next(i: NativeValueFlow.Instruction) = flow.instructions[i.address + i.size]
    private fun harmless(i: NativeValueFlow.Instruction): Boolean = i.op in setOf("mov", "movabs", "lea", "nop") &&
        (i.op in setOf("lea", "nop") || NativeValueFlow.memory(i.args.first()) == null || frame.address(i.address, i.args.first()) != null)
    private fun localCopy(i: NativeValueFlow.Instruction): Boolean = harmless(i) &&
        (i.op in setOf("lea", "nop") || i.args.all { operand ->
            NativeValueFlow.memory(operand) == null || frame.address(i.address, operand) != null
        })
    private fun factory(start: Long): Long? {
        var at = start; val seen = hashSetOf<Long>()
        while (seen.size < 32 && seen.add(at)) {
            val i = flow.instructions[at] ?: return null
            if (i.op == "call") return at.takeIf { callee(it) in setOf(
                "com.oracle.svm.core.snippets.ImplicitExceptions.createDivisionByZeroException",
                "com.oracle.svm.core.snippets.ImplicitExceptions.createNullPointerException") }
            if (i.op == "jmp") at = NativeValueFlow.number(i.args.first()) ?: return null
            else { if (!localCopy(i)) return null; at += i.size }
        }
        return null
    }
    private fun readEncoding(at: Long, operand: String, read: Long, active: Set<Pair<Long,String>> = emptySet()): NativeValueFlow.Encoding? {
        val reg = NativeValueFlow.register(operand)?.name ?: return null
        if (NativeScalarEntry.width(operand) !in setOf(4, 8) || at to reg in active) return null
        val defs = flow.reaching(at, NativeValueFlow.Location.Register(reg))
        if (defs.isEmpty()) return null
        val encodings = defs.map { address ->
            if (address == read) NativeValueFlow.Encoding.COMPRESSED_REFERENCE else {
                val i = flow.instructions[address] ?: return null
                val nextActive = active + (at to reg)
                when (i.op) {
                    "mov" -> {
                        val width = NativeScalarEntry.width(i.args[0]) ?: return null
                        if (width != NativeScalarEntry.width(i.args.last())) return null
                        val encoding = readEncoding(address, i.args.last(), read, nextActive) ?: return null
                        if (encoding == NativeValueFlow.Encoding.ADDRESS && width != 8) return null
                        encoding
                    }
                    "lea" -> {
                        val m = NativeValueFlow.memory(i.args.last()) ?: return null
                        if (NativeScalarEntry.width(i.args.first()) != 8 || m.base != "r14" || m.scale != 8 || m.offset != 0L || m.index == null ||
                            readEncoding(address, m.index, read, nextActive) != NativeValueFlow.Encoding.COMPRESSED_REFERENCE) return null
                        NativeValueFlow.Encoding.ADDRESS
                    }
                    else -> return null
                }
            }
        }
        return encodings.distinct().singleOrNull()
    }
    private fun fromRead(at: Long, operand: String, read: Long): Boolean =
        readEncoding(at, operand, read) == NativeValueFlow.Encoding.COMPRESSED_REFERENCE
    private fun definition(at: Long, operand: String): NativeValueFlow.Instruction? {
        var before = at; var reg = NativeValueFlow.register(operand) ?: return null
        val seen = hashSetOf<Pair<Long,String>>()
        while (seen.add(before to reg.name)) {
            val i = flow.reaching(before, reg).singleOrNull()?.let(flow.instructions::get) ?: return null
            val source = i.args.getOrNull(1)?.let(NativeValueFlow::register)
            if (i.op != "mov" || source == null) return i
            if (NativeScalarEntry.width(i.args[0]) != NativeScalarEntry.width(i.args[1])) return null
            before = i.address; reg = source
        }
        return null
    }
    private fun stringLength(shift: NativeValueFlow.Instruction, read: Long): Set<Long>? {
        if (shift.op != "shr" || shift.args.last() != "cl" || NativeScalarEntry.width(shift.args[0]) != 4) return null
        val length = definition(shift.address, shift.args[0]) ?: return null
        val lm = length.args.getOrNull(1)?.let(NativeValueFlow::memory) ?: return null
        if (length.op != "mov" || lm.base != "r14" || lm.scale != 8 || lm.index == null || lm.offset != 4L || lm.bytes != 4) return null
        val bytes = definition(length.address, lm.index) ?: return null
        val bm = bytes.args.getOrNull(1)?.let(NativeValueFlow::memory) ?: return null
        if (bytes.op != "mov" || bm.base != "r14" || bm.scale != 8 || bm.index == null || bm.offset != 4L || bm.bytes != 4 ||
            !fromRead(bytes.address, bm.index, read)) return null
        val coder = definition(shift.address, "ecx") ?: return null
        val cm = coder.args.getOrNull(1)?.let(NativeValueFlow::memory) ?: return null
        return setOf(length.address, bytes.address, coder.address).takeIf { coder.op in setOf("movsx", "movzx") && cm.base == "r14" && cm.scale == 8 && cm.index != null && cm.offset == 12L &&
            cm.bytes == 1 && fromRead(coder.address, cm.index, read) }
    }
    fun prove(): List<Proof> {
        val proofs = arrayListOf<Proof>()
        for (cmp in flow.instructions.values) {
            if (cmp.op != "cmp") continue
            val bound = NativeValueFlow.number(cmp.args.last()) ?: continue
            val m = NativeValueFlow.memory(cmp.args.first()) ?: continue
            if (m.bytes != 4 || m.offset != 4L || m.index != null || NativeScalarEntry.register(flow, cmp.address, m.base, 8) != "rdi") continue
            val branch = next(cmp) ?: continue
            // Array lengths are nonnegative. Both signed and unsigned bounds
            // therefore describe the same present/absent split for a fixed index.
            val threshold = when (branch.op) {
                "je", "jz", "jne", "jnz" -> if (bound == 0L) 1L else continue
                "jl", "jb", "jge", "jae" -> bound
                "jle", "jbe", "jg", "ja" -> bound + 1
                else -> continue
            }
            if (threshold !in 1..Int.MAX_VALUE.toLong()) continue
            val index = (threshold - 1).toInt()
            val elementOffset = 8L + index * 4L
            val target = NativeValueFlow.number(branch.args.first()) ?: continue
            val badTaken = branch.op in setOf("je", "jz", "jl", "jb", "jle", "jbe")
            val bad = if (badTaken) target else branch.address + branch.size
            val good = if (badTaken) branch.address + branch.size else target
            val failure = factory(bad) ?: continue
            var at = good; var read: Long? = null; var call: Long? = null; var nullGuard: Long? = null
            val seen = hashSetOf<Long>()
            while (seen.size < 32 && seen.add(at)) {
                val i = flow.instructions[at] ?: break
                if (i.op == "call") { call = at; break }
                val mem = i.args.getOrNull(1)?.let(NativeValueFlow::memory)
                if (i.op == "mov" && mem?.bytes == 4 && mem.offset == elementOffset && mem.index == null &&
                    NativeScalarEntry.register(flow, at, mem.base, 8) == "rdi") {
                    if (read != null) break
                    read = at
                } else if (i.op == "test" && i.args[0] == i.args[1] && read?.let { fromRead(at, i.args[0], it) } == true) {
                    val b = next(i) ?: break
                    if (b.op !in setOf("je", "jz") || NativeValueFlow.number(b.args.first())?.let(::factory) != failure) break
                    nullGuard = b.address; at = b.address + b.size; break
                } else if (!localCopy(i)) break
                at += i.size
            }
            val element = read ?: continue
            if (callee(failure)?.endsWith(".createDivisionByZeroException") == true) {
                if (index != 0) continue // The parsing renderer currently supports args[0] only.
                val parse = call ?: continue
                if (callee(parse) != "java.lang.Integer.parseInt" || readEncoding(parse, "rdi", element) != NativeValueFlow.Encoding.ADDRESS) continue
                var i = next(flow.instructions.getValue(parse)); var zero: Long? = null
                repeat(12) {
                    val insn = i ?: return@repeat
                    if (insn.op == "test" && insn.args[0] == insn.args[1] && NativeScalarEntry.width(insn.args[0]) == 4) {
                        val value = scalar.value(insn.address, insn.args[0])
                        val b = next(insn)
                        if (value?.atom?.address == parse && value.atom.alternatives.isEmpty() && value.offset == 0 && b?.op in setOf("je", "jz"))
                            zero = NativeValueFlow.number(b!!.args.first())?.let(::factory)
                        i = null
                    } else i = if (localCopy(insn)) next(insn) else null
                }
                if (zero == failure) proofs += Proof(branch.address, good == target, element, parse, index)
            } else if (nullGuard != null) {
                // The normal continuation is exactly a compact String.length
                // computation, with no calls or heap writes before its result.
                var matched = false; val visited = hashSetOf<Long>(); val loads = hashSetOf<Long>()
                while (visited.size < 32 && visited.add(at)) {
                    val i = flow.instructions[at] ?: break
                    val lengthLoads = stringLength(i, element)
                    if (lengthLoads != null) { matched = loads == lengthLoads; break }
                    if (i.op !in setOf("test", "je", "jz", "nop", "lea")) {
                        if (NativeValueFlow.memory(i.args.first()) != null) break
                        if (i.args.getOrNull(1)?.let(NativeValueFlow::memory) != null) loads += i.address
                    }
                    if (i.op in setOf("je", "jz")) {
                        val fail = NativeValueFlow.number(i.args.first())?.let(::factory)
                        if (fail == null || callee(fail)?.endsWith(".createNullPointerException") != true) break
                    } else if (i.op !in setOf("test", "movsx", "movzx") && !harmless(i)) break
                    at += i.size
                }
                // A second array read could have a different evaluation point.
                val reads = flow.instructions.values.count { i ->
                    val a = i.args.getOrNull(1)?.let(NativeValueFlow::memory)
                    i.op == "mov" && a?.bytes == 4 && a.offset == elementOffset && a.index == null &&
                        NativeScalarEntry.register(flow, i.address, a.base, 8) == "rdi"
                }
                if (matched && reads == 1) proofs += Proof(branch.address, good == target, element, null, index)
            }
        }
        return proofs
    }
    companion object {
        fun prepare(method: Method) {
            if (!method.javaMain) return
            val flow = NativeStaticInitialization.graph(method) ?: return
            val proof = NativeOptionalArrayInput(flow) { at ->
                flow.instructions[at]?.args?.firstOrNull()?.let(NativeValueFlow::number)?.let(method.binaryFile.svmMapping()::getMethodName)?.substringBefore('(')
            }.prove().singleOrNull() ?: return
            // Keep exception CFG edges intact; render the proved operand default
            // after the existing operation and handler have been reconstructed.
            if (proof.parse != null) method.nativeDefaultedParsingCalls.add(proof.parse)
            else method.nativeOptionalStringInput = proof
        }
    }
}
