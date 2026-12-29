package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.BinaryFile

/** Resolve the actual accessor's virtual slot against the exact fresh class.
 * Both direct and virtual targets must agree; a Java member name alone is not
 * evidence that a native invocation cannot mutate its receiver. */
internal object NativeReflectiveReadOnly {
    private fun entry(binary: BinaryFile, address: Long): NativeValueFlow? {
        val f = NativeStaticInitialization.graph(binary, address) ?: return null
        return NativeValueFlow.create(f.instructions.values.toList(), entryArguments = true,
            exceptionTargets = f.exceptionTargets, terminatingCalls = f.terminatingCalls, preservedCalls = f.preservedCalls)
    }
    fun prove(binary: BinaryFile, memberOffset: Long, fields: NativeConstructedFields.Summary): Boolean {
        fun reject(stage: Int): Boolean {
            if (System.getenv("NIA_CODEGEN_TRACE") == "1") System.err.println("reflective-reader proof rejected at stage $stage")
            return false
        }
        val metadata = NativeReflectiveMember(binary)
        val member = metadata.read(memberOffset) ?: return reject(3)
        if (member.kind != "java.lang.reflect.Method" || member.owner != fields.type || member.parameters.isNotEmpty()) return reject(4)
        val accessor = metadata.methodAccessor(memberOffset) ?: return reject(5)
        val declaring = metadata.declaringClass(memberOffset) ?: return reject(6)
        val implementations = binary.svmMapping().getMappedMethods().values.filter {
            it.className == "com.oracle.svm.core.reflect.SubstrateMethodAccessor" && it.methodName == "invoke"
        }
        val owner = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")), NativeValueFlow.Encoding.ADDRESS)
        val targets = linkedSetOf<Long>()
        for (implementation in implementations) {
            val flow = entry(binary, implementation.address) ?: return reject(13)
            for (call in flow.instructions.values.filter { it.op == "call" && NativeValueFlow.register(it.args.first()) != null }) {
                val adapterField = NativeFieldRead.scalar(flow, call.address, call.args.first(), owner) ?: return reject(15)
                if (adapterField.bytes != 8) return reject(16)
                val adapter = binary.readHeapCodePointer(accessor, adapterField.offset) ?: return reject(17)
                val adapterFlow = entry(binary, adapter) ?: return reject(18)
                val delegated = adapterFlow.instructions.values.filter { it.op == "call" && NativeValueFlow.register(it.args.first()) != null }
                if (delegated.isEmpty() || delegated.any {
                    NativeScalarEntry.register(adapterFlow, it.address, it.args.first(), 8) != "rdx" ||
                        NativeScalarEntry.register(adapterFlow, it.address, "rdi", 8) != "rdi"
                }) return reject(23)
                // The adapter may check arity and wrap exceptions, but must not
                // publish or write through the receiver before delegation.
                val beforeDelegate = HashSet<Long>()
                val todo = ArrayDeque<Long>(); todo.addAll(delegated.map { it.address })
                while (todo.isNotEmpty()) {
                    val at = todo.removeLast()
                    if (beforeDelegate.add(at)) todo.addAll(adapterFlow.predecessors[at].orEmpty())
                }
                for (i in adapterFlow.instructions.values.filter { it.address in beforeDelegate }) {
                    if (Long.MIN_VALUE !in adapterFlow.reaching(i.address, NativeValueFlow.Location.Register("rdi"))) continue
                    if (i.address in delegated.map { it.address }) continue
                    if (i.op == "call" && i.address !in adapterFlow.terminatingCalls) return reject(35)
                    val effect = InsnWriteEffects.of(i.mnemonic, i.operands, false) ?: return reject(36)
                    if ("rdi" in effect.reads) return reject(37)
                }
                val roots = NativeScalarFlow(flow).wordDefinitions(call.address, "rdx") ?: return reject(39)
                for (root in roots) {
                    val load = flow.instructions[root.address] ?: return reject(41)
                    val memory = load.args.lastOrNull()?.let(NativeValueFlow::memory) ?: return reject(42)
                    if (load.op != "mov" || memory.bytes != 8) return reject(43)
                    val target = if (memory.index == null && flow.pointer(load.address,
                            NativeValueFlow.Location.Register(memory.base)) == owner) {
                        binary.readHeapCodePointer(accessor, memory.offset)
                    } else {
                        // Class hub is decoded from the concrete receiver's
                        // header. The vtable displacement comes from accessor.
                        if (memory.offset != 0L || memory.scale != 1 || memory.index == null) return reject(50)
                        val hub = NativeFieldRead.reference(flow, load.address, memory.base,
                            NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rsi")), NativeValueFlow.Encoding.ADDRESS))
                        // Object headers additionally shift away hub flags, so
                        // validate their native decode separately below.
                        if (hub != null || !decodedHub(flow, load.address, memory.base)) return reject(55)
                        val index = NativeScalarFlow(flow).wordDefinitions(load.address, memory.index)?.singleOrNull() ?: return reject(56)
                        val extend = flow.instructions[index.address] ?: return reject(57)
                        if (extend.op != "movsxd") return reject(58)
                        val slot = NativeFieldRead.scalar(flow, extend.address, extend.args.last(), owner) ?: return reject(59)
                        if (slot.bytes != 4) return reject(60)
                        val displacement = binary.readHeapWord(accessor, slot.offset) ?: return reject(61)
                        if (displacement < 0 || displacement % 8 != 0) return reject(62)
                        binary.readHeapCodePointer(declaring, displacement.toLong())
                    } ?: return reject(64)
                    val info = binary.svmMapping().getMethodInfo(target) ?: return reject(65)
                    if (info.className != member.owner || info.methodName != member.name) return reject(66)
                    targets.add(target)
                }
            }
        }
        val target = targets.singleOrNull() ?: return reject(71)
        val reader = entry(binary, target) ?: return reject(72)
        return NativeReceiverReadOnly.prove(reader, fields.fields) { address ->
            NativeTailSafepoint.isPreservingStub(binary.svmMapping().getMethodName(address))
        }
    }
    private fun decodedHub(flow: NativeValueFlow, at: Long, operand: String): Boolean {
        val decode = NativeScalarFlow(flow).wordDefinitions(at, operand)?.singleOrNull()?.let { flow.instructions[it.address] } ?: return false
        if (decode.op != "lea") return false
        val memory = NativeValueFlow.memory(decode.args.last()) ?: return false
        if (memory.base != "r14" || memory.index == null || memory.scale != 8 || memory.offset != 0L) return false
        val shift = NativeScalarFlow(flow).wordDefinitions(decode.address, memory.index)?.singleOrNull()?.let { flow.instructions[it.address] } ?: return false
        if (shift.op != "shr" || NativeValueFlow.number(shift.args.last()) != 5L) return false
        val receiver = NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rsi")), NativeValueFlow.Encoding.ADDRESS)
        return NativeFieldRead.scalar(flow, shift.address, shift.args.first(), receiver) == NativeFieldRead.Read(0, 4)
    }
}
