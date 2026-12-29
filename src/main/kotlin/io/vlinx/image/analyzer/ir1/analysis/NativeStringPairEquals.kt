package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

/** Full equality of two dynamic Strings, with identity, null, coder, byte
 * length and empty-array paths joining the same boolean consumer. */
internal object NativeStringPairEquals {
    fun prepare(method: Method) {
        if (!method.javaMain) return
        val binary = method.binaryFile
        val raw = NativeStaticInitialization.graph(method) ?: return
        val flow = NativeValueFlow.create(raw.instructions.values.toList(), entryArguments = true,
            exceptionTargets = raw.exceptionTargets, terminatingCalls = raw.terminatingCalls, preservedCalls = raw.preservedCalls) ?: return
        val strings = NativeMainString(flow)
        fun next(i: NativeValueFlow.Instruction): NativeValueFlow.Instruction? {
            var at = i.address + i.size
            while (flow.instructions[at]?.op == "nop") at += flow.instructions.getValue(at).size
            return flow.instructions[at]
        }
        fun nullExit(at: Long): Boolean {
            var i = flow.instructions[at] ?: return false
            while (i.op == "nop") i = next(i) ?: return false
            return i.op == "call" && NativeValueFlow.number(i.args.first())?.let(binary.svmMapping()::getMethodName)
                ?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException") == true
        }
        for (call in flow.instructions.values) {
            if (call.op != "call" || NativeValueFlow.number(call.args.first())?.let(binary.svmMapping()::getMethodName)?.substringBefore('(') !=
                "com.oracle.svm.graal.stubs.SVMIntrinsicStubsGen.arrayRegionEqualsS1S1") continue
            if (NativeWordConstant.value(flow, call.address, "rsi") != 8L || NativeWordConstant.value(flow, call.address, "rcx") != 8L) continue
            val a = strings.bytes(call.address, "rdi") ?: continue
            val b = strings.bytes(call.address, "rdx") ?: continue
            if (!strings.stableAt(a.input, call.address) || !strings.stableAt(b.input, call.address)) continue
            if (a.input == b.input || !strings.length(call.address, "r8", b)) continue
            val identity = flow.instructions.values.singleOrNull { i -> i.op == "cmp" && i.args.size == 2 &&
                ((strings.sameInput(i.address, i.args[0], a.input) && strings.sameInput(i.address, i.args[1], b.input)) ||
                 (strings.sameInput(i.address, i.args[0], b.input) && strings.sameInput(i.address, i.args[1], a.input))) } ?: continue
            val firstBranch = next(identity)?.takeIf { it.op in setOf("je", "jz") } ?: continue
            // Preserve which String is the actual receiver when the other is null.
            val receiver = listOf(a, b).singleOrNull { input -> flow.instructions.values.any { i ->
                i.address < identity.address && i.op == "test" && i.args.size == 2 && i.args[0] == i.args[1] &&
                    strings.sameInput(i.address, i.args[0], input.input) && next(i)?.let { branch ->
                        branch.op in setOf("je", "jz") && NativeValueFlow.number(branch.args.first())?.let(::nullExit) == true
                    } == true
            } } ?: continue
            val other = if (receiver == a) b else a
            val test = next(call)?.takeIf { it.op == "test" && it.args == listOf("eax", "eax") } ?: continue
            val result = next(test)?.takeIf { it.op in setOf("jne", "jnz") } ?: continue
            val exits = NativeEquivalentExit(flow, call.address)
            val success = exits.destination(NativeValueFlow.number(result.args.first()) ?: continue) ?: continue
            val failure = exits.destination(result.address + result.size) ?: continue
            if (success == failure || exits.destination(NativeValueFlow.number(firstBranch.args.first()) ?: continue) != success) continue
            val branches = linkedMapOf(firstBranch.address to false)
            var at = firstBranch.address + firstBranch.size
            var coder = false; var length = false; var nullable = false; var empty = false; var safe = true
            val seen = HashSet<Long>()
            while (at != call.address && safe) {
                if (!seen.add(at)) { safe = false; break }
                val i = flow.instructions[at]
                if (i == null) { safe = false; break }
                if (i.op in setOf("cmp", "test")) {
                    val branch = next(i)
                    if (branch == null) { safe = false; break }
                    val target = NativeValueFlow.number(branch.args.firstOrNull().orEmpty())
                    val mem = i.args.lastOrNull()?.let(NativeValueFlow::memory)
                    val isCoder = i.op == "cmp" && mem?.base == "r14" && mem.index != null && mem.scale == 8 && mem.offset == 12L && mem.bytes == 1 &&
                        ((strings.coder(i.address, i.args[0], a.input) && strings.sameInput(i.address, mem.index, b.input)) ||
                         (strings.coder(i.address, i.args[0], b.input) && strings.sameInput(i.address, mem.index, a.input)))
                    val isLength = i.op == "cmp" && ((strings.length(i.address, i.args[0], a) && strings.length(i.address, i.args[1], b)) ||
                        (strings.length(i.address, i.args[0], b) && strings.length(i.address, i.args[1], a)))
                    val zero = i.op == "test" && i.args.size == 2 && i.args[0] == i.args[1]
                    val isNull = zero && strings.sameInput(i.address, i.args[0], other.input)
                    val isEmpty = zero && (strings.length(i.address, i.args[0], a) || strings.length(i.address, i.args[0], b))
                    val isBytes = zero && (strings.sameBytes(i.address, i.args[0], a) || strings.sameBytes(i.address, i.args[0], b))
                    safe = when {
                        isCoder || isLength -> branch.op in setOf("jne", "jnz") && target?.let(exits::destination) == failure
                        isNull -> branch.op in setOf("je", "jz") && target?.let(exits::destination) == failure
                        isEmpty -> branch.op in setOf("je", "jz") && target?.let(exits::destination) == success
                        isBytes -> branch.op in setOf("je", "jz") && target?.let(::nullExit) == true
                        else -> false
                    }
                    coder = coder || isCoder; length = length || isLength; nullable = nullable || isNull; empty = empty || isEmpty
                    branches[branch.address] = false; at = branch.address + branch.size; continue
                }
                val memory = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (i.op !in setOf("nop", "mov", "movsx", "movzx", "lea") || (i.op != "nop" && memory != null && NativeValueFlow.stack(i.args.first()) == null)) { safe = false; break }
                at += i.size
            }
            if (!safe || !coder || !length || !nullable || !empty) continue
            method.nativeApiBranches.putAll(branches)
            method.nativeStringEquals[call.address] = "args[${receiver.input.index}].equals(args[${other.input.index}])"
        }
    }
}
