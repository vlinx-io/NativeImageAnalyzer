package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Lift full-length Latin-1/UTF-16 case-insensitive regions only when both
 * coder branches feed one boolean consumer with matching complete operands. */
internal object NativeCaseInsensitiveEquals {
    fun prepare(method: Method) {
        if (!method.javaMain) return
        val binary = method.binaryFile
        val raw = NativeStaticInitialization.graph(method) ?: return
        val flow = NativeValueFlow.create(raw.instructions.values.toList(), entryArguments = true,
            exceptionTargets = raw.exceptionTargets, terminatingCalls = raw.terminatingCalls, preservedCalls = raw.preservedCalls) ?: return
        val strings = NativeMainString(flow)
        fun name(i: NativeValueFlow.Instruction) = NativeValueFlow.number(i.args.firstOrNull().orEmpty())?.let(binary.svmMapping()::getMethodName)?.substringBefore('(')
        fun image(at: Long, register: String) = flow.pointer(at, NativeValueFlow.Location.Register(register))?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject
        fun next(i: NativeValueFlow.Instruction): NativeValueFlow.Instruction? {
            var at = i.address + i.size
            while (flow.instructions[at]?.op == "nop") at += flow.instructions.getValue(at).size
            return flow.instructions[at]
        }
        fun nullExit(start: Long): Boolean {
            var at = start; val seen = HashSet<Long>()
            while (seen.add(at)) {
                val i = flow.instructions[at] ?: return false
                if (i.op == "call") return name(i)?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException") == true
                if (i.op != "nop" && (i.op != "lea" || NativeValueFlow.register(i.args.first()) == null)) return false
                at += i.size
            }
            return false
        }
        for (call in flow.instructions.values.filter { it.op == "call" && name(it) == "java.lang.StringLatin1.regionMatchesCI" }) {
            val bytes = strings.bytes(call.address, "rdi") ?: continue
            if (!strings.stableAt(bytes.input, call.address)) continue
            val constant = image(call.address, "rdx") ?: continue
            val length = NativeWordConstant.value(flow, call.address, "r8") ?: continue
            if (length !in 0..Int.MAX_VALUE.toLong() || NativeWordConstant.value(flow, call.address, "rsi") != 0L ||
                NativeWordConstant.value(flow, call.address, "rcx") != 0L || binary.heapObjectClassName(constant.offset) != "[B" ||
                binary.readHeapWord(constant.offset, 4)?.toLong() != length) continue
            val other = flow.instructions.values.singleOrNull { i -> i.op == "call" && name(i) == "java.lang.StringLatin1.regionMatchesCI_UTF16" &&
                image(i.address, "rdi") == constant && strings.bytes(i.address, "rdx")?.input == bytes.input &&
                NativeWordConstant.value(flow, i.address, "rsi") == 0L && NativeWordConstant.value(flow, i.address, "rcx") == 0L &&
                NativeWordConstant.value(flow, i.address, "r8") == length } ?: continue
            val exits = NativeEquivalentExit(flow, call.address)
            val resultTestAt = exits.destination(call.address + call.size) ?: continue
            if (exits.destination(other.address + other.size) != resultTestAt) continue
            val test = flow.instructions[resultTestAt]?.takeIf { it.op == "test" && it.args == listOf("eax", "eax") } ?: continue
            val result = next(test)?.takeIf { it.op in setOf("je", "jz") } ?: continue
            val failure = exits.destination(NativeValueFlow.number(result.args.first()) ?: continue) ?: continue
            val success = exits.destination(result.address + result.size) ?: continue
            if (failure == success) continue
            val identity = flow.instructions.values.singleOrNull { i -> i.op == "cmp" && i.args.size == 2 &&
                strings.sameInput(i.address, i.args[0], bytes.input) && NativeValueFlow.number(i.args[1])?.let { encoded ->
                    encoded > 0 && binary.readHeapReference(encoded * 8, 4) == constant.offset && binary.readHeapWord(encoded * 8, 12)?.and(255) == 0 &&
                        (binary.getInstanceFromHeap(encoded * 8)?.value as? StringInstanceInfo)?.value?.length?.toLong() == length
                } == true } ?: continue
            val literal = binary.getInstanceFromHeap(NativeValueFlow.number(identity.args[1])!! * 8)?.value as? StringInstanceInfo ?: continue
            val first = next(identity)?.takeIf { it.op in setOf("jne", "jnz") } ?: continue
            if (exits.destination(first.address + first.size) != success) continue
            val branches = linkedMapOf(first.address to true)
            var at = NativeValueFlow.number(first.args.first()) ?: continue
            var checkedLength = false; var checkedCoder = false; var safe = true
            val seen = HashSet<Long>()
            while (at != call.address && safe) {
                if (!seen.add(at)) { safe = false; break }
                val i = flow.instructions[at]
                if (i == null) { safe = false; break }
                if (i.op in setOf("cmp", "test")) {
                    val branch = next(i)
                    if (branch == null) { safe = false; break }
                    val target = NativeValueFlow.number(branch.args.firstOrNull().orEmpty())
                    val zero = i.op == "test" && i.args.size == 2 && i.args[0] == i.args[1]
                    val isBytes = zero && strings.sameBytes(i.address, i.args[0], bytes)
                    val isCoder = zero && strings.coder(i.address, i.args[0], bytes.input)
                    val shift = if (i.op == "cmp") strings.definition(i.address, i.args[0]) else null
                    val isLength = shift?.op == "shr" && shift.args.last() == "cl" && NativeScalarEntry.width(shift.args.first()) == 4 &&
                        strings.length(shift.address, shift.args.first(), bytes) && strings.coder(shift.address, "rcx", bytes.input) &&
                        NativeValueFlow.number(i.args.last()) == length
                    safe = when {
                        isBytes -> branch.op in setOf("je", "jz") && target?.let(::nullExit) == true
                        isLength -> branch.op in setOf("jne", "jnz") && target?.let(exits::destination) == failure
                        isCoder -> branch.op in setOf("je", "jz") && target != null && straightCall(flow, branch.address + branch.size) == other.address && straightCall(flow, target) == call.address
                        else -> false
                    }
                    checkedLength = checkedLength || isLength; checkedCoder = checkedCoder || isCoder
                    branches[branch.address] = isCoder
                    at = if (isCoder) target ?: break else branch.address + branch.size
                    continue
                }
                val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (i.op !in setOf("nop", "mov", "movsx", "movzx", "lea", "shr") || (i.op != "nop" && memory != null && NativeValueFlow.stack(i.args.first()) == null)) { safe = false; break }
                at += i.size
            }
            if (!safe || !checkedLength || !checkedCoder) continue
            method.nativeApiBranches.putAll(branches)
            method.nativeStringEquals[call.address] = "args[${bytes.input.index}].equalsIgnoreCase($literal)"
        }
    }
    private fun straightCall(flow: NativeValueFlow, start: Long): Long? {
        var at = start; val seen = HashSet<Long>()
        while (seen.add(at)) {
            val i = flow.instructions[at] ?: return null
            if (i.op == "call") return at
            if (i.op !in setOf("mov", "lea", "nop") || (i.op != "nop" && NativeValueFlow.register(i.args.first()) == null)) return null
            at += i.size
        }
        return null
    }
}
