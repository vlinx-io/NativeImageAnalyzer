package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

/** Redundant negative-size guards may defer to the same Java multi-array allocation. */
internal object NativeArraySizeGuards {
    fun prepare(method: Method) {
        val flow = NativeStaticInitialization.graph(method) ?: return
        val scalar = NativeScalarFlow(flow)
        val frame = NativeStackFrame(flow)
        fun entry(at: Long, operand: String): String? = NativeScalarEntry.register(flow, at, operand, 4)
            ?.takeIf { method.entryParameterTypes[it] == "int" }
        val arrays = flow.instructions.values.mapNotNull { i ->
            if (i.op != "call" || NativeValueFlow.number(i.args.first())?.let { method.binaryFile.svmMapping().getMethodName(it) } !=
                "com.oracle.svm.core.graal.snippets.SubstrateAllocationSnippets.newMultiArrayStub") return@mapNotNull null
            val rank = scalar.value(i.address, "esi")?.let { if (it.atom == null) it.offset else null } ?: return@mapNotNull null
            val dimensions = NativeArrayDimensions.expressions(flow, i.address, rank, ::entry) ?: return@mapNotNull null
            i.address to dimensions.toSet()
        }.toMap()
        if (arrays.isEmpty()) return
        fun pure(i: NativeValueFlow.Instruction): Boolean {
            if (i.op == "nop" || i.op == "lea") return true
            if (i.op !in setOf("mov", "movabs")) return false
            return i.args.all { operand -> NativeValueFlow.memory(operand)?.let { mem ->
                val offset = frame.address(i.address, operand)
                offset != null && mem.bytes > 0 && offset < 0 && offset + mem.bytes <= 0
            } != false }
        }
        val goodEdges = linkedMapOf<Long, Long>()
        for (branch in flow.instructions.values.sortedByDescending { it.address }) {
            if (branch.op !in setOf("jl", "jnge", "jge", "jnl")) continue
            val test = flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get) ?: continue
            val operand = when {
                test.op == "test" && test.args[0] == test.args[1] -> test.args[0]
                test.op == "cmp" && NativeValueFlow.number(test.args[1]) == 0L -> test.args[0]
                else -> continue
            }
            val input = entry(test.address, operand) ?: continue
            val target = NativeValueFlow.number(branch.args.first()) ?: continue
            val negative = branch.op in setOf("jl", "jnge")
            val bad = if (negative) target else branch.address + branch.size
            val good = if (negative) branch.address + branch.size else target
            val badSeen = hashSetOf<Long>()
            fun throws(at: Long): Boolean {
                if (!badSeen.add(at)) return false
                val i = flow.instructions[at] ?: return false
                if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) return false
                if (i.op == "call") return NativeValueFlow.number(i.args.first())?.let { method.binaryFile.svmMapping().getMethodName(it) } ==
                    "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNegativeArraySizeException" && entry(at, "edi") == input
                if (!pure(i)) return false
                val next = flow.successors[at].orEmpty()
                return next.size == 1 && throws(next.single())
            }
            if (!throws(bad)) continue
            val seen = hashSetOf<Long>()
            fun allocates(at: Long): Boolean {
                if (!seen.add(at)) return false
                arrays[at]?.let { return input in it }
                val i = flow.instructions[at] ?: return false
                if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) return false
                goodEdges[at]?.let { return allocates(it) }
                if (!pure(i) && i.op !in setOf("test", "cmp")) return false
                val next = flow.successors[at].orEmpty()
                return next.size == 1 && allocates(next.single())
            }
            if (!allocates(good)) continue
            goodEdges[branch.address] = good
            method.nativeApiBranches[branch.address] = good == target
        }
    }
}
