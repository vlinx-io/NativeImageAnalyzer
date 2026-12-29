package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method

internal object NativeReflectiveAccess {
    fun prepare(method: Method) {
        val binary = method.binaryFile
        val mapping = binary.svmMapping()
        if ((0 until method.getAsmInsnsSize()).none { index -> method.getAsmInsnByIndex(index)?.let { i ->
                i.mnemonic == "call" && NativeValueFlow.number(i.opStr)?.let(mapping::getMethodName)
                    ?.substringBefore('(') in setOf("java.lang.reflect.Field.getOverrideFieldAccessor",
                        "java.lang.reflect.Constructor.newInstanceWithCaller", "java.lang.reflect.Method.isCallerSensitive")
            } == true }) return
        val flow = NativeStaticInitialization.graph(method) ?: return
        val metadata = NativeReflectiveMember(binary)
        fun frame(at: Long) = mapping.getInlineStack(at).orEmpty()
        fun invokeSite(at: Long) = frame(at).takeIf { stack -> stack.any {
            it.className == "java.lang.reflect.Method" && it.methodName == "invoke"
        } }?.lastOrNull()
        val arrays by lazy { NativeVarargsAnalysis(method) }
        for (entry in flow.instructions.values.filter { it.op == "call" }) {
            if (NativeValueFlow.number(entry.args.first())?.let(mapping::getMethodName)?.substringBefore('(') !=
                "java.lang.reflect.Method.isCallerSensitive") continue
            val site = invokeSite(entry.address + entry.size) ?: continue
            val methodObject = flow.pointer(entry.address, NativeValueFlow.Location.Register("rdi"))
                ?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            val member = metadata.read(methodObject.offset) ?: continue
            if (member.kind != "java.lang.reflect.Method" || member.parameters.isNotEmpty()) continue
            val accessor = metadata.methodAccessor(methodObject.offset) ?: continue
            val invocations = flow.instructions.values.filter { call -> call.op == "call" &&
                NativeValueFlow.number(call.args.first())?.let(mapping::getMethodName)?.substringBefore('(') ==
                    "com.oracle.svm.core.reflect.SubstrateMethodAccessor.invoke" && invokeSite(call.address + call.size) == site }
            if (invocations.isEmpty()) continue
            if (invocations.any { call -> flow.pointer(call.address, NativeValueFlow.Location.Register("rdi"))
                    ?.origins != setOf(NativeValueFlow.Origin.ImageObject(accessor)) }) continue
            val arguments = invocations.map { call -> arrays.allocationAt(call.address, "rdx") }
            if (arguments.any { it?.className != "[Ljava.lang.Object;" || it.length != 0 }) continue
            val receivers = invocations.map { flow.pointer(it.address, NativeValueFlow.Location.Register("rsi")) }.distinct()
            val receiver = receivers.singleOrNull() ?: continue
            val candidates = listOf("rsi", "rbx", "rbp", "r12", "r13") + flow.instructions.values.mapNotNull {
                it.args.firstOrNull()?.takeIf { operand -> NativeValueFlow.stack(operand)?.bytes == 8 }
            }.distinct()
            val operand = candidates.firstOrNull { value ->
                val location = NativeValueFlow.register(value) ?: NativeValueFlow.stack(value) ?: return@firstOrNull false
                flow.pointer(entry.address, location) == receiver
            } ?: continue
            fun continuation(from: Long): Long? {
                var at = from; val seen = HashSet<Long>()
                while (seen.add(at)) {
                    val i = flow.instructions[at] ?: return null
                    at = when (i.op) { "nop" -> at + i.size; "jmp" -> NativeValueFlow.number(i.args.first()) ?: return null; else -> return at }
                }
                return null
            }
            val end = invocations.map { continuation(it.address + it.size) }.distinct().singleOrNull() ?: continue
            val lifted = NativeApiRegion.prove(flow, entry.address + entry.size, end, invocations.map { it.address }.toSet(),
                arguments.map { it!!.pointer }.distinct(), { at ->
                    val call = flow.instructions.getValue(at)
                    val target = NativeValueFlow.number(call.args.first())?.let(mapping::getMethodName)?.substringBefore('(')
                    invokeSite(call.address + call.size) == site && target in setOf("java.lang.reflect.AccessibleObject.checkAccess",
                        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
                        "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewArray")
                }, { at ->
                    val i = flow.instructions[at]
                    i?.op == "call" && invokeSite(i.address + i.size) == site &&
                        NativeValueFlow.number(i.args.first())?.let(mapping::getMethodName)
                            ?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw") == true
                })
            if (lifted) method.nativeApiCalls[entry.address] = NativeApiCall("java.lang.reflect.Method.invoke", "Object",
                listOf("rdi", operand), end)
        }
        fun getSite(at: Long) = frame(at).takeIf { stack -> stack.any {
            it.className == "java.lang.reflect.Field" && it.methodName == "get"
        } }?.lastOrNull()
        val accessibleSlot by lazy { NativeBooleanSetter.field(binary, "java.lang.reflect.AccessibleObject", "setAccessible0") }
        for (call in flow.instructions.values.filter { it.op == "call" }) {
            if (NativeValueFlow.number(call.args.first())?.let(mapping::getMethodName)?.substringBefore('(') !=
                "java.lang.reflect.AccessibleObject.checkCanSetAccessible") continue
            if (frame(call.address + call.size).none { it.className == "java.lang.reflect.Field" && it.methodName == "setAccessible" }) continue
            val field = flow.pointer(call.address, NativeValueFlow.Location.Register("rdi"))
                ?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            if (metadata.read(field.offset)?.kind != "java.lang.reflect.Field") continue
            var next = call.address + call.size
            while (flow.instructions[next]?.op == "nop") next += flow.instructions.getValue(next).size
            val store = flow.instructions[next] ?: continue
            if (store.op != "mov" || NativeValueFlow.number(store.args.last()) != 1L) continue
            val memory = NativeValueFlow.memory(store.args.first()) ?: continue
            if (memory.base != "r14" || memory.index != null || memory.bytes != 1 ||
                memory.offset - field.offset != accessibleSlot) continue
            method.nativeApiCalls[call.address] = NativeApiCall("java.lang.reflect.Field.setAccessible", "void",
                listOf("rdi", "1"), store.address + store.size, setOf(1))
        }
        for (call in flow.instructions.values.filter { it.op == "call" }) {
            if (NativeValueFlow.number(call.args.first())?.let(mapping::getMethodName)?.substringBefore('(') !=
                "java.lang.reflect.Constructor.newInstanceWithCaller") continue
            if (frame(call.address + call.size).none { it.className == "java.lang.reflect.Constructor" && it.methodName == "newInstance" }) continue
            val receiver = flow.pointer(call.address, NativeValueFlow.Location.Register("rdi"))
                ?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            if (metadata.read(receiver.offset)?.kind != "java.lang.reflect.Constructor") continue
            method.nativeApiCalls[call.address] = NativeApiCall("java.lang.reflect.Constructor.newInstance", "Object",
                listOf("rdi", "rsi"), call.address + call.size)
        }
        for (call in flow.instructions.values.filter { it.op == "call" && NativeValueFlow.number(it.args.first()) == null }) {
            val site = getSite(call.address + call.size) ?: continue
            val receiver = flow.pointer(call.address, NativeValueFlow.Location.Register("rdi")) ?: continue
            val accessor = receiver.origins.singleOrNull() as? NativeValueFlow.Origin.Call ?: continue
            if (mapping.getMethodName(accessor.target ?: continue)?.substringBefore('(') !=
                "java.lang.reflect.Field.getOverrideFieldAccessor") continue
            val producer = flow.instructions[accessor.address] ?: continue
            if (getSite(producer.address + producer.size) != site) continue
            val field = flow.pointer(producer.address, NativeValueFlow.Location.Register("rdi"))
                ?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            if (metadata.read(field.offset)?.kind != "java.lang.reflect.Field") continue
            val objectPointer = flow.pointer(call.address, NativeValueFlow.Location.Register("rsi")) ?: continue
            // Find a live operand at region entry, not a stale argument register
            // left over from the accessor's own call ABI.
            val operands = listOf("rsi", "rbx", "rbp", "r12", "r13") + flow.instructions.values.mapNotNull {
                it.args.firstOrNull()?.takeIf { text -> NativeValueFlow.stack(text)?.bytes == 8 }
            }.distinct()
            val objectOperand = operands.firstOrNull { operand ->
                val location = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return@firstOrNull false
                flow.pointer(producer.address, location) == objectPointer
            } ?: continue
            // Normal paths must reach the virtual call; other exits must be
            // implicit checks attributed to this same Field.get invocation.
            fun implicit(target: Long): Boolean = flow.instructions[target]?.let { exit ->
                    exit.op == "call" && getSite(exit.address + exit.size) == site &&
                        NativeValueFlow.number(exit.args.first())?.let(mapping::getMethodName)
                            ?.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.throw") == true
                } == true
            val active = HashSet<Long>(); val proven = HashSet<Long>()
            fun safe(at: Long): Boolean {
                if (at == call.address || implicit(at) || at in proven) return true
                if (!active.add(at)) return false
                val i = flow.instructions[at] ?: return false
                if (i.op !in setOf("mov", "movzx", "movsx", "movsxd", "lea", "shr", "cmp", "test", "nop") &&
                    !i.op.startsWith("j")) return false
                if (i.op !in setOf("cmp", "test", "lea", "nop") &&
                    i.args.firstOrNull()?.let(NativeValueFlow::memory) != null) return false
                val next = flow.successors[at].orEmpty()
                if (next.isEmpty() || !next.all(::safe)) return false
                active.remove(at); proven.add(at); return true
            }
            if (!safe(producer.address + producer.size)) continue
            method.nativeApiCalls[producer.address] = NativeApiCall("java.lang.reflect.Field.get", "Object",
                listOf("rdi", objectOperand), call.address + call.size)
        }
    }
}
