package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Propagate an immutable literal through a proved fresh constructor and a
 * receiver-only read region. Unknown calls, escapes and writes fail closed. */
internal object NativeConstructedLiteral {
    fun prepare(method: Method) {
        if (method.nativeApiCalls.values.none { it.name == "java.lang.reflect.Constructor.newInstance" }) return
        fun trace(message: String) { if (System.getenv("NIA_CODEGEN_TRACE") == "1") System.err.println("constructed-literal: $message") }
        val binary = method.binaryFile
        val flow = NativeStaticInitialization.graph(method) ?: return
        val arrays = NativeVarargsAnalysis(method)
        val readOnly = HashMap<Pair<Long, String>, Boolean>()
        fun pointer(at: Long, value: String) = (NativeValueFlow.register(value) ?: NativeValueFlow.stack(value))?.let { flow.pointer(at, it) }
        fun image(at: Long, value: String) = pointer(at, value)?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject
        for (load in flow.instructions.values) {
            if (load.op != "mov" || NativeScalarEntry.width(load.args.first()) != 4) continue
            val memory = NativeValueFlow.memory(load.args.last()) ?: continue
            if (memory.index != null || memory.bytes != 4 || memory.offset < 4) continue
            val owner = pointer(load.address, memory.base) ?: continue
            val origin = owner.origins.singleOrNull() as? NativeValueFlow.Origin.Call ?: continue
            val constructor = method.nativeApiCalls[origin.address] ?: continue
            if (constructor.name != "java.lang.reflect.Constructor.newInstance") continue
            trace("constructor-origin load=${load.address.toString(16)}")
            val member = image(origin.address, constructor.operands[0]) ?: continue
            val binding = NativeReflectiveConstructor.at(binary, member.offset, origin.target ?: continue) ?: continue
            val fields = NativeConstructedFields.at(binary, binding.factory) ?: continue
            trace("fields=$fields")
            val argument = fields.referenceArguments[memory.offset] ?: continue
            val rawAdapter = NativeStaticInitialization.graph(binary, binding.adapter) ?: continue
            val adapter = NativeValueFlow.create(rawAdapter.instructions.values.toList(), entryArguments = true,
                exceptionTargets = rawAdapter.exceptionTargets, terminatingCalls = rawAdapter.terminatingCalls,
                preservedCalls = rawAdapter.preservedCalls) ?: continue
            val calls = adapter.instructions.values.filter { it.op == "call" &&
                NativeScalarEntry.register(adapter, it.address, it.args.first(), 8) == binding.targetRegister }
            if (calls.isEmpty()) continue
            val input = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument(binding.arrayRegister)), NativeValueFlow.Encoding.ADDRESS)
            val element = calls.map { NativeNullableFieldRead.reference(adapter, it.address, argument, input) }.distinct().singleOrNull() ?: continue
            trace("element=$element")
            if (element.bytes != 4 || element.offset < 8 || element.offset % 4 != 0L) continue
            val allocation = arrays.allocationAt(origin.address, constructor.operands[1]) ?: continue
            if (allocation.className != "[Ljava.lang.Object;" || (element.offset - 8) / 4 >= (allocation.length ?: continue)) continue
            trace("array=$allocation")
            val stores = flow.fieldWrites(origin.address, allocation.pointer, element.offset, 4, allocation.births)
            trace("stores=$stores")
            if (stores.missing.isNotEmpty() || stores.sites.isEmpty()) continue
            val constants = stores.sites.map { at ->
                val store = flow.instructions.getValue(at)
                val encoded = NativeValueFlow.number(store.args.last())
                if (encoded != null && encoded in 1..0xffffffffL && binary.getInstanceFromHeap(encoded * 8)?.value is StringInstanceInfo)
                    encoded * 8 else null
            }
            val literal = constants.distinct().singleOrNull() ?: continue
            trace("literal=$literal")
            // Traverse the lifted public-operation projection, including all
            // alternatives. Only private stack copies may carry the fresh owner.
            val seen = HashSet<Long>(); val todo = ArrayDeque<Long>(); todo.add(constructor.continuation)
            var safe = true; var reached = false
            while (todo.isNotEmpty() && safe) {
                val at = todo.removeLast()
                if (!seen.add(at)) continue
                if (at == load.address) { reached = true; continue }
                val i = flow.instructions[at]
                if (i == null) { safe = false; break }
                if (at in flow.terminatingCalls) continue
                val api = method.nativeApiCalls[at]
                if (api != null) {
                    safe = when (api.name) {
                        "java.lang.reflect.Method.invoke" -> pointer(at, api.operands[1]) == owner && image(at, api.operands[0])?.let { m ->
                            readOnly.getOrPut(m.offset to fields.type) { NativeReflectiveReadOnly.prove(binary, m.offset, fields) }
                        } == true
                        "java.lang.reflect.Field.get" -> pointer(at, api.operands[1]) == owner
                        "java.lang.reflect.Field.setAccessible" -> image(at, api.operands[0]) != null
                        else -> false
                    }
                    if (!safe) trace("rejected API ${api.name} at ${at.toString(16)}")
                    if (safe) todo.add(api.continuation)
                    continue
                }
                if (i.op == "call") {
                    val name = NativeValueFlow.number(i.args.first())?.let(binary.svmMapping()::getMethodName)?.substringBefore('(')
                    safe = when (name) {
                        "java.lang.reflect.Field.toString" -> image(at, "rdi")?.let { binary.heapObjectClassName(it.offset) == "java.lang.reflect.Field" } == true
                        "java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln", "java.io.PrintStream.println" -> {
                            val value = pointer(at, "rsi")
                            value != null && value.origins.isNotEmpty() && value.origins.all { from -> when (from) {
                                is NativeValueFlow.Origin.ImageObject -> binary.heapObjectClassName(from.offset) in setOf("java.lang.String", "java.lang.reflect.Field")
                                is NativeValueFlow.Origin.Call -> {
                                    val producer = flow.instructions[from.address]
                                    val getter = method.nativeApiCalls.values.any { it.name == "java.lang.reflect.Field.get" &&
                                        producer != null && it.continuation == producer.address + producer.size }
                                    getter || from.target?.let(binary.svmMapping()::getMethodName)?.substringBefore('(') == "java.lang.reflect.Field.toString"
                                }
                                else -> false
                            } }
                        }
                        else -> false
                    }
                    if (!safe) { trace("rejected call $name at ${at.toString(16)}"); break }
                }
                val destination = i.args.firstOrNull()?.let(NativeValueFlow::memory)
                if (destination != null && i.op !in setOf("cmp", "test", "lea", "nop") && NativeValueFlow.stack(i.args.first()) == null) {
                    trace("rejected write $i"); safe = false; break
                }
                val next = flow.successors[at].orEmpty() - flow.exceptionTargets[at].orEmpty()
                if (next.isEmpty()) { safe = false; break }
                todo.addAll(next)
            }
            trace("region safe=$safe reached=$reached")
            if (!safe || !reached) continue
            val test = flow.instructions[load.address + load.size] ?: continue
            val branch = flow.instructions[test.address + test.size] ?: continue
            if (test.op != "test" || test.args != listOf(load.args.first(), load.args.first()) || branch.op !in setOf("je", "jz")) continue
            val cut = NativeValueFlow.create(flow.instructions.values.map {
                if (it.address == branch.address) NativeValueFlow.Instruction(it.address, it.size, "nop", "") else it
            }, exceptionTargets = flow.exceptionTargets, terminatingCalls = flow.terminatingCalls, preservedCalls = flow.preservedCalls) ?: continue
            val prints = cut.instructions.values.filter { it.op == "call" &&
                NativeValueFlow.number(it.args.first())?.let(binary.svmMapping()::getMethodName)?.substringBefore('(') in
                    setOf("java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln") &&
                NativeFieldRead.reference(cut, it.address, "rsi", owner) == NativeFieldRead.Read(memory.offset, 4) }
            trace("prints=${prints.map { it.address.toString(16) }}")
            if (prints.isEmpty()) continue
            for (print in prints) {
                val stream = cut.pointer(print.address, NativeValueFlow.Location.Register("rdi"))?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
                if (binary.heapObjectClassName(stream.offset) != "java.io.PrintStream") continue
                method.nativeApiBranches[branch.address] = false
                method.nativeConstructedPrints[print.address] = NativeLiteralPrint.Arguments(stream.offset, literal)
            }
        }
    }
}
