package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformParsingWrapper

/** Defer a redundant String[] bounds check to the same element access at a
 * platform parsing call. Both the failing bounds check and the read are proved. */
internal object NativeParsingArrayGuard {
    fun prepare(method: Method) {
        val registers = method.entryParameterTypes.filterValues { it in setOf("java.lang.String[]", "[Ljava.lang.String;", "[Ljava/lang/String;") }.keys +
            if (method.javaMain) setOf("rdi") else emptySet()
        if (registers.isEmpty()) return
        val native = NativeStaticInitialization.graph(method) ?: return
        val flow = NativeValueFlow.create(native.instructions.values.toList(), entryArguments = true,
            exceptionTargets = native.exceptionTargets, terminatingCalls = native.terminatingCalls,
            preservedCalls = native.preservedCalls, entryPointerRegisters = registers) ?: return
        val scalar = NativeScalarFlow(flow); val frame = NativeStackFrame(flow)
        fun local(i: NativeValueFlow.Instruction): Boolean = i.op in setOf("mov", "movabs", "lea", "nop") &&
            (i.op in setOf("lea", "nop") || i.args.all { operand -> NativeValueFlow.memory(operand)?.let {
                frame.address(i.address, operand) != null
            } != false })
        for (branch in flow.instructions.values) {
            if (branch.op !in setOf("jb", "jnae", "jae", "jnb", "je", "jz", "jne", "jnz")) continue
            val cmp = flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get) ?: continue
            if (cmp.op != "cmp") continue
            val directLength = cmp.args[0].let(NativeValueFlow::memory)?.takeIf {
                branch.op in setOf("je", "jz", "jne", "jnz") && NativeValueFlow.number(cmp.args[1]) == 0L
            }
            val limit: Long
            val length: NativeScalarFlow.Value
            val load: NativeValueFlow.Instruction
            val memory: NativeValueFlow.Memory
            if (directLength != null) {
                // A Java array length is nonnegative: length == 0 is exactly
                // the bounds failure for element zero. On that edge the length
                // passed to the exception factory is the constant zero.
                limit = 1L
                length = NativeScalarFlow.Value(null, 0)
                load = cmp
                memory = directLength
            } else {
                if (branch.op !in setOf("jb", "jnae", "jae", "jnb") || NativeScalarEntry.width(cmp.args[0]) != 4) continue
                limit = NativeValueFlow.number(cmp.args[1])?.takeIf { it in 1..Int.MAX_VALUE.toLong() } ?: continue
                length = scalar.value(cmp.address, cmp.args[0]) ?: continue
                val atom = length.atom?.takeIf { it.alternatives.isEmpty() && length.offset == 0 } ?: continue
                load = flow.instructions[atom.address] ?: continue
                if (load.op != "mov") continue
                memory = load.args.getOrNull(1)?.let(NativeValueFlow::memory) ?: continue
            }
            if (memory.bytes != 4 || memory.offset != 4L || memory.index != null) continue
            val owner = flow.pointer(load.address, NativeValueFlow.Location.Register(memory.base)) ?: continue
            if (owner.encoding != NativeValueFlow.Encoding.ADDRESS || owner.origins.any { it !is NativeValueFlow.Origin.Argument || it.register !in registers }) continue
            val target = NativeValueFlow.number(branch.args.first()) ?: continue
            val badTaken = branch.op in setOf("jb", "jnae", "je", "jz")
            val bad = if (badTaken) target else branch.address + branch.size
            val good = if (badTaken) branch.address + branch.size else target
            var at = bad; val seen = hashSetOf<Long>(); var throws = false
            while (seen.add(at)) {
                val i = flow.instructions[at] ?: break
                if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) break
                if (i.op == "call") {
                    throws = NativeValueFlow.number(i.args.first())?.let { method.binaryFile.svmMapping().getMethodName(it) } ==
                        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewOutOfBoundsExceptionWithArgs" &&
                        scalar.value(at, "edi") == NativeScalarFlow.Value(null, (limit - 1).toInt()) && scalar.value(at, "esi") == length
                    break
                }
                if (!local(i) || flow.successors[at].orEmpty().size != 1) break
                at = flow.successors.getValue(at).single()
            }
            if (!throws) continue
            at = good; seen.clear(); var element: Long? = null; var parse: Long? = null
            while (seen.add(at) && seen.size <= 30) {
                val i = flow.instructions[at] ?: break
                if (flow.exceptionTargets[at].orEmpty().isNotEmpty()) break
                if (i.op == "call") {
                    val name = NativeValueFlow.number(i.args.first())?.let { method.binaryFile.svmMapping().getMethodName(it) }
                    if (name in setOf("java.lang.Integer.parseInt", "java.lang.Long.parseLong") ||
                        (name != null && PlatformParsingWrapper.at(method, at, name) != null)) parse = at
                    break
                }
                val m = i.args.getOrNull(1)?.let(NativeValueFlow::memory)
                if (i.op == "mov" && m != null && m.index == null && m.bytes == 4 && m.offset == 8 + (limit - 1) * 4 &&
                    flow.pointer(at, NativeValueFlow.Location.Register(m.base)) == owner) {
                    if (element != null) break
                    element = at
                } else if (!local(i)) break
                if (flow.successors[at].orEmpty().size != 1) break
                at = flow.successors.getValue(at).single()
            }
            val read = element ?: continue; val call = parse ?: continue
            val active = hashSetOf<Pair<Long, String>>()
            fun source(at: Long, register: String): Boolean {
                if (!active.add(at to register)) return false
                val defs = flow.reaching(at, NativeValueFlow.Location.Register(register))
                if (defs.isEmpty()) return false
                return defs.all { def ->
                    if (def == read) true else {
                        val i = flow.instructions[def] ?: return@all false
                        when(i.op) {
                            "mov" -> NativeValueFlow.register(i.args.last())?.let { source(def, it.name) } == true
                            "lea" -> NativeValueFlow.memory(i.args.last())?.let { m -> m.base == "r14" && m.scale == 8 && m.offset == 0L && m.index?.let { source(def, it) } == true } == true
                            else -> false
                        }
                    }
                }
            }
            if (!source(call, "rdi")) continue
            method.nativeApiBranches[branch.address] = good == target
        }
    }
}
