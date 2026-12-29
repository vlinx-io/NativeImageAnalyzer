package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** A complete compact-String equality region, including identity/coder/length
 * exits. Currently the typed input proof accepts elements of main's String[]. */
internal object NativeStringEquals {
    fun prepare(method: Method) {
        if (!method.javaMain) return
        val binary = method.binaryFile
        val raw = NativeStaticInitialization.graph(method) ?: return
        val flow = NativeValueFlow.create(raw.instructions.values.toList(), entryArguments = true,
            exceptionTargets = raw.exceptionTargets, terminatingCalls = raw.terminatingCalls, preservedCalls = raw.preservedCalls) ?: return
        val scalar = NativeScalarFlow(flow)
        fun definition(at: Long, operand: String) = scalar.wordDefinitions(at, operand)?.singleOrNull()?.let { flow.instructions[it.address] }
        fun next(i: NativeValueFlow.Instruction): NativeValueFlow.Instruction? {
            var at = i.address + i.size
            while (flow.instructions[at]?.op == "nop") at += flow.instructions.getValue(at).size
            return flow.instructions[at]
        }
        for (call in flow.instructions.values) {
            if (call.op != "call" || NativeValueFlow.number(call.args.first())?.let(binary.svmMapping()::getMethodName)?.substringBefore('(') !=
                "com.oracle.svm.graal.stubs.SVMIntrinsicStubsGen.arrayRegionEqualsS1S1") continue
            val length = NativeWordConstant.value(flow, call.address, "r8") ?: continue
            if (length !in 0..Int.MAX_VALUE.toLong() || NativeWordConstant.value(flow, call.address, "rsi") != 8L ||
                NativeWordConstant.value(flow, call.address, "rcx") != 8L) continue
            val constant = flow.pointer(call.address, NativeValueFlow.Location.Register("rdi"))?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            if (binary.heapObjectClassName(constant.offset) != "[B" || binary.readHeapWord(constant.offset, 4)?.toLong() != length) continue
            val decode = definition(call.address, "rdx") ?: continue
            val decoded = decode.args.lastOrNull()?.let(NativeValueFlow::memory) ?: continue
            if (decode.op != "lea" || decoded.base != "r14" || decoded.index == null || decoded.scale != 8 || decoded.offset != 0L) continue
            val bytes = definition(decode.address, decoded.index) ?: continue
            val byteField = bytes.args.lastOrNull()?.let(NativeValueFlow::memory) ?: continue
            if (bytes.op != "mov" || byteField.base != "r14" || byteField.index == null || byteField.scale != 8 || byteField.offset != 4L || byteField.bytes != 4) continue
            val input = definition(bytes.address, byteField.index) ?: continue
            val element = input.args.lastOrNull()?.let(NativeValueFlow::memory) ?: continue
            if (input.op != "mov" || element.index != null || element.bytes != 4 || element.offset < 8 || element.offset % 4 != 0L ||
                NativeScalarEntry.register(flow, input.address, element.base, 8) != "rdi") continue
            val typed = NativeMainString(flow)
            if (typed.input(bytes.address, byteField.index)?.let { typed.stableAt(it, call.address) } != true) continue
            fun sameInput(at: Long, operand: String) = scalar.sameBits(at, operand, bytes.address, byteField.index)
            fun sameBytes(at: Long, operand: String) = scalar.sameBits(at, operand, decode.address, decoded.index)
            val identities = flow.instructions.values.filter { i -> i.op == "cmp" && i.args.size == 2 &&
                NativeValueFlow.register(i.args.first()) != null && sameInput(i.address, i.args.first()) &&
                NativeValueFlow.number(i.args.last())?.let { encoded -> encoded > 0 &&
                    binary.readHeapReference(encoded * 8, 4) == constant.offset &&
                    (binary.readHeapWord(encoded * 8, 12)?.and(255) == 0) &&
                    (binary.getInstanceFromHeap(encoded * 8)?.value as? StringInstanceInfo)?.value?.length?.toLong() == length
                } == true }
            val identity = identities.singleOrNull() ?: continue
            val literal = binary.getInstanceFromHeap(NativeValueFlow.number(identity.args.last())!! * 8)?.value as? StringInstanceInfo ?: continue
            val identityBranch = next(identity)?.takeIf { it.op in setOf("je", "jz") } ?: continue
            val resultTest = next(call)?.takeIf { it.op == "test" && it.args == listOf("eax", "eax") } ?: continue
            val resultBranch = next(resultTest)?.takeIf { it.op in setOf("jne", "jnz") } ?: continue
            fun destination(start: Long) = NativeEquivalentExit(flow, call.address).destination(start)
            val success = destination(NativeValueFlow.number(resultBranch.args.first()) ?: continue) ?: continue
            val failure = destination(resultBranch.address + resultBranch.size) ?: continue
            if (success == failure || destination(NativeValueFlow.number(identityBranch.args.first()) ?: continue) != success) continue
            val branches = linkedMapOf(identityBranch.address to false)
            var at = identityBranch.address + identityBranch.size
            var coder = false; var size = false; var safe = true
            val seen = HashSet<Long>()
            while (at != call.address && safe) {
                if (!seen.add(at)) { safe = false; break }
                val i = flow.instructions[at]
                if (i == null) { safe = false; break }
                if (i.op == "cmp" || i.op == "test") {
                    val branch = next(i)
                    if (branch == null) { safe = false; break }
                    val mem = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                    val exit = NativeValueFlow.number(branch.args.firstOrNull().orEmpty())
                    val zero = i.op == "test" && i.args.size == 2 && i.args[0] == i.args[1] && sameBytes(i.address, i.args[0])
                    val isCoder = i.op == "cmp" && mem?.base == "r14" && mem.index != null && mem.scale == 8 && mem.offset == 12L &&
                        mem.bytes == 1 && NativeValueFlow.number(i.args.last()) == 0L && sameInput(i.address, mem.index)
                    val isLength = i.op == "cmp" && mem?.base == "r14" && mem.index != null && mem.scale == 8 && mem.offset == 4L &&
                        mem.bytes == 4 && NativeValueFlow.number(i.args.last()) == length && sameBytes(i.address, mem.index)
                    safe = when {
                        isCoder || isLength -> branch.op in setOf("jne", "jnz") && exit?.let(::destination) == failure
                        zero -> branch.op in setOf("je", "jz") && exit?.let { target ->
                            flow.instructions[target]?.let { e -> e.op == "call" && NativeValueFlow.number(e.args.first())?.let(binary.svmMapping()::getMethodName)
                                ?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException") == true }
                        } == true
                        else -> false
                    }
                    coder = coder || isCoder; size = size || isLength
                    branches[branch.address] = false; at = branch.address + branch.size
                    continue
                }
                val mem = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (i.op !in setOf("nop", "mov", "lea") || (i.op != "nop" && mem != null && NativeValueFlow.stack(i.args.first()) == null)) { safe = false; break }
                at += i.size
            }
            if (!safe || !coder || !size) continue
            method.nativeApiBranches.putAll(branches)
            method.nativeStringEquals[call.address] = "args[${(element.offset - 8) / 4}].equals($literal)"
        }
    }
}
