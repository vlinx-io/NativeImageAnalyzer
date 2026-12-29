package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Encoding
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Origin
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Pointer
import io.vlinx.image.analyzer.ir1.stmt.CallStmt

/** Native allocation evidence. No Java is rewritten until all required facts have been proved. */
internal class NativeVarargsAnalysis(private val method: Method) {
    data class Allocation(
        val pointer: Pointer,
        val className: String,
        val length: Int?,
        val births: Set<Long>,
        val initialization: Set<Long>
    )

    /** Use the SVM extent, including handlers that radare2's ordinary CFG can omit. */
    private fun nativeFlow(start: Long, entryArguments: Boolean = false): NativeValueFlow? {
        val mapping = method.binaryFile.svmMapping()
        val end = mapping.getNextMethodAddr(start)
        if (end <= start || end - start > 1_000_000) return null
        val instructions = method.binaryFile.getCapstone().disasm(method.binaryFile.readMemory(start, (end - start).toInt()), start)
            .map { Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr) }
        val returns = instructions.filter { it.op == "call" }.associateBy { it.address + it.size }
        val byAddress = instructions.associateBy { it.address }
        val exceptions = HashMap<Long, MutableSet<Long>>()
        for (ip in mapping.exceptionIPEntriesInRange(start, end)) {
            val source = returns[ip.absoluteAddress] ?: byAddress[ip.absoluteAddress] ?: return null
            exceptions.getOrPut(source.address) { linkedSetOf() }.add(ip.absoluteAddress + ip.exceptionOffset)
        }
        val exits = instructions.filter { it.op == "call" && runtimeExit(NativeValueFlow.number(it.args.first())) }
            .mapTo(HashSet()) { it.address }
        return NativeValueFlow.create(instructions, entryArguments, exceptions, exits)
    }

    private val flow: NativeValueFlow? by lazy {
        if (method.binaryFile is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) nativeFlow(method.addr) else null
    }
    private val constantMemo = HashMap<Pair<Long, Location>, Long?>()
    private val constantActive = HashSet<Pair<Long, Location>>()

    private fun name(target: Long?): String? = target?.let {
        method.binaryFile.svmMapping().getMethodName(it)?.substringBefore('(')
    }

    private fun runtimeExit(target: Long?): Boolean {
        val qualified = name(target).orEmpty()
        return (qualified.startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.") &&
            qualified.substringAfterLast('.').startsWith("throw")) || qualified in setOf(
            "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters",
            "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithCalleeSavedRegisters",
            "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
            "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError")
    }

    private fun headerClass(before: Long, operand: String): String? {
        val reg = NativeValueFlow.register(operand) ?: return null
        val value = flow?.pointer(before, reg) ?: return null
        if (value.encoding != Encoding.OBJECT_HEADER) return null
        val hub = value.origins.singleOrNull() as? Origin.ImageObject ?: return null
        if (method.binaryFile.heapObjectClassName(hub.offset) != "java.lang.Class") return null
        return method.binaryFile.resolveClassNameFromHubOffset(hub.offset)?.takeIf { it.isNotBlank() }
    }

    private fun constant(before: Long, operand: String): Long? {
        NativeValueFlow.number(operand)?.let { return it }
        val location = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return null
        return constant(before, location)
    }

    private fun constant(before: Long, location: Location): Long? {
        val graph = flow ?: return null
        val key = before to location
        if (constantMemo.containsKey(key)) return constantMemo[key]
        if (!constantActive.add(key)) return null
        val values = graph.reaching(before, location).map { addr ->
            val insn = graph.instructions[addr]
            when {
                insn == null -> null
                location is Location.Stack && NativeValueFlow.stack(insn.args[0]) != location -> null
                insn.op == "mov" || insn.op == "movabs" -> constant(addr, insn.args.last())
                insn.op == "xor" && insn.args.size == 2 && insn.args[0] == insn.args[1] -> 0L
                else -> null
            }
        }
        constantActive.remove(key)
        val value = values.distinct().singleOrNull()
        constantMemo[key] = value
        return value
    }

    /** Recognize a bump-pointer update to the same thread-local slot that supplied the address. */
    private fun bumpCommit(origin: Origin.ThreadLocalLoad, header: Long): Long? {
        val graph = flow ?: return null
        val objectPointer = Pointer(setOf(origin), Encoding.ADDRESS)
        val region = graph.region(setOf(origin.address), header)
        val commits = region.mapNotNull { addr ->
            val insn = graph.instructions.getValue(addr)
            if (insn.op != "mov") return@mapNotNull null
            val dest = NativeValueFlow.memory(insn.args[0]) ?: return@mapNotNull null
            if (dest.base != "r15" || dest.index != null || dest.offset != origin.offset || dest.bytes != 8) return@mapNotNull null
            val end = NativeValueFlow.register(insn.args.last()) ?: return@mapNotNull null
            val definition = graph.reaching(addr, end).singleOrNull()?.let { graph.instructions[it] } ?: return@mapNotNull null
            if (definition.op != "lea") return@mapNotNull null
            val increment = NativeValueFlow.memory(definition.args.last()) ?: return@mapNotNull null
            if (increment.index != null || increment.offset <= 0 || increment.offset % 8 != 0L) return@mapNotNull null
            if (graph.pointer(definition.address, Location.Register(increment.base)) != objectPointer) return@mapNotNull null
            // Every path from the load to this header must include this update.
            if (reachesWithout(origin.address, header, addr)) return@mapNotNull null
            addr
        }
        return commits.singleOrNull()
    }

    private fun reachesWithout(start: Long, end: Long, excluded: Long): Boolean {
        val graph = flow ?: return true
        if (start == excluded) return false
        val seen = HashSet<Long>()
        val todo = ArrayDeque<Long>()
        todo.add(start)
        while (todo.isNotEmpty()) {
            val addr = todo.removeLast()
            if (addr == excluded || !seen.add(addr)) continue
            if (addr == end) return true
            todo.addAll(graph.successors[addr].orEmpty())
        }
        return false
    }

    internal fun allocationAt(before: Long, operand: String): Allocation? {
        val graph = flow ?: return null
        val location = NativeValueFlow.register(operand) ?: NativeValueFlow.stack(operand) ?: return null
        return allocation(graph.pointer(before, location) ?: return null, before)
    }

    private fun allocation(pointer: Pointer, before: Long): Allocation? {
        val graph = flow ?: return null
        if (pointer.encoding != Encoding.ADDRESS || pointer.origins.isEmpty() || pointer.origins.size > 16) return null
        val classes = linkedSetOf<String>()
        val lengths = linkedSetOf<Long>()
        val births = linkedSetOf<Long>()
        val initialization = linkedSetOf<Long>()
        for (origin in pointer.origins) {
            when (origin) {
                is Origin.ThreadLocalLoad -> {
                    val localPointer = Pointer(setOf(origin), Encoding.ADDRESS)
                    val headers = graph.region(setOf(origin.address), before).mapNotNull { addr ->
                        val insn = graph.instructions.getValue(addr)
                        if (insn.op != "mov") return@mapNotNull null
                        val dest = NativeValueFlow.memory(insn.args[0]) ?: return@mapNotNull null
                        if (dest.index != null || dest.offset != 0L || dest.bytes != 4) return@mapNotNull null
                        if (graph.pointer(addr, Location.Register(dest.base)) != localPointer) return@mapNotNull null
                        val type = headerClass(addr, insn.args.last()) ?: return@mapNotNull null
                        addr to type
                    }
                    val (header, type) = headers.singleOrNull() ?: return null
                    initialization.add(bumpCommit(origin, header) ?: return null)
                    initialization.add(header)
                    births.add(header)
                    classes.add(type)
                    if (type.startsWith("[")) {
                        val writes = graph.fieldWrites(before, localPointer, 4, 4, setOf(header))
                        if (writes.missing.isNotEmpty() || writes.sites.isEmpty()) return null
                        for (site in writes.sites) {
                            val insn = graph.instructions.getValue(site)
                            lengths.add(constant(site, insn.args.last()) ?: return null)
                            initialization.add(site)
                        }
                    }
                }
                is Origin.Call -> {
                    val callee = name(origin.target)
                    if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(callee)) return null
                    val type = headerClass(origin.address, "rdi") ?: return null
                    val isArr = io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(callee)
                    if (type.startsWith("[") != isArr) return null
                    classes.add(type)
                    births.add(origin.address)
                    initialization.add(origin.address)
                    if (isArr) lengths.add(constant(origin.address, "rsi") ?: return null)
                }
                else -> return null
            }
        }
        val type = classes.singleOrNull() ?: return null
        val length = if (type.startsWith("[")) lengths.singleOrNull()?.takeIf { it in 0..1024 }?.toInt() ?: return null else null
        return Allocation(pointer, type, length, births, initialization)
    }

    private fun acyclic(starts: Set<Long>, end: Long): Boolean {
        val graph = flow ?: return false
        val colors = HashMap<Long, Int>()
        fun visit(address: Long): Boolean {
            if (address == end) return true
            if (colors[address] == 1) return false
            if (colors[address] == 2) return true
            colors[address] = 1
            for (next in graph.successors[address].orEmpty()) if (!visit(next)) return false
            colors[address] = 2
            return true
        }
        return starts.all { visit(it) }
    }

    private fun integerCacheValue(cache: Origin.ImageArrayElement): NativeScalarFlow.Value? {
        val graph = flow ?: return null
        val table = method.binaryFile.findArrayElementAt(cache.offset) ?: return null
        if (table.className != "[Ljava.lang.Integer;" || table.index != 0L || table.elementWidth != 4 || table.length !in 1..1024) return null
        var low: Int? = null
        for (index in 0 until table.length) {
            val objectOffset = method.binaryFile.readHeapReference(table.instance.offset, 8L + index * 4L) ?: return null
            if (method.binaryFile.heapObjectClassName(objectOffset) != "java.lang.Integer") return null
            val value = method.binaryFile.readHeapWord(objectOffset, 4) ?: return null
            if (index == 0) low = value
            if (value != low!! + index) return null
        }
        val scalar = NativeScalarFlow(graph)
        val indexValue = scalar.value(cache.address, cache.index) ?: return null
        // The upper register half must be zero: the actual memory operand uses a 64-bit index.
        val indexDefs = graph.reaching(cache.address, Location.Register(cache.index))
        if (indexDefs.isEmpty() || indexDefs.any { address ->
                val insn = graph.instructions[address]
                insn == null || !insn.args[0].matches(Regex("(?:e[abcd]x|e[sd]i|e[sb]p|r(?:[89]|1[0-5])d)"))
            }) return null
        val guarded = graph.instructions.values.any { branch ->
            if (branch.op !in setOf("jb", "jnae", "jae", "jnb")) return@any false
            val cmp = graph.predecessors[branch.address]?.singleOrNull()?.let { graph.instructions[it] } ?: return@any false
            if (cmp.op != "cmp" || constant(cmp.address, cmp.args.last()) != table.length.toLong()) return@any false
            if (scalar.value(cmp.address, cmp.args.first()) != indexValue) return@any false
            val target = NativeValueFlow.number(branch.args.first()) ?: return@any false
            val inRange = if (branch.op in setOf("jb", "jnae")) target else branch.address + branch.size
            if (inRange !in graph.successors[branch.address].orEmpty()) return@any false
            // Removing the in-range edge must make the table read unreachable from method entry.
            val seen = HashSet<Long>()
            val todo = ArrayDeque<Long>()
            todo.add(graph.instructions.keys.minOrNull()!!)
            while (todo.isNotEmpty()) {
                val address = todo.removeLast()
                if (!seen.add(address)) continue
                for (next in graph.successors[address].orEmpty()) {
                    if (address != branch.address || next != inRange) todo.add(next)
                }
            }
            cache.address !in seen
        }
        if (!guarded) return null
        return indexValue.copy(offset = indexValue.offset + low!!)
    }

    /** All stores must either be the proved construction or have a disjoint address. */
    private fun unchanged(allocated: Allocation, before: Long, allowedStores: Set<Long>, metadataOwners: List<Allocation> = emptyList()): Boolean {
        val graph = flow ?: return false
        if (!acyclic(allocated.births, before)) return false
        val disjoint = NativeMemoryDisjoint(graph)
        val size = when (allocated.className) {
            "[Ljava.lang.Object;" -> 8L + 4L * (allocated.length ?: return false)
            "java.lang.Integer" -> 8L
            "java.lang.Double", "java.lang.String" -> 16L
            else -> return false
        }
        for (address in graph.region(allocated.births, before)) {
            if (address == before || address in allowedStores) continue
            val insn = graph.instructions.getValue(address)
            if (insn.args.any { '[' in it && NativeValueFlow.memory(it) == null }) return false
            if (insn.op in setOf("push", "pop", "pushfq", "popfq", "enter", "leave") ||
                (insn.op != "call" && "rsp" in InsnWriteEffects.of(insn.mnemonic, insn.operands, false)!!.writes)) return false
            // These can write a second memory operand or an implicit destination.
            if ((insn.op.contains("xchg") && insn.args.any { '[' in it }) || insn.op.startsWith("lock") ||
                insn.op.startsWith("stos") || insn.op.startsWith("rep") ||
                insn.op in setOf("movsb", "movsw", "movsq")) return false
            if (insn.op == "call") {
                if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(name(NativeValueFlow.number(insn.args.first())))) return false
                continue
            }
            val dest = NativeValueFlow.memory(insn.args.first()) ?: continue
            if (insn.op in setOf("cmp", "test", "lea", "nop", "bt") || insn.op.startsWith("prefetch")) continue
            if (insn.op !in setOf("mov", "movsd", "movss", "movq", "movd", "vmovsd", "vmovss")) return false
            if (NativeValueFlow.stack(insn.args.first()) != null) continue
            // Constants cannot carry an escaping object reference. For any other store,
            // require a recognized source whose allocation identities exclude this object.
            val constant = NativeValueFlow.number(insn.args.last())
            val source = NativeValueFlow.register(insn.args.last())?.let { graph.pointer(address, it) }
            if (constant == null && (source == null || source.origins.any { it in allocated.pointer.origins })) return false
            if (disjoint.excludes(address, dest, allocated.pointer, size)) continue
            if (metadataOwners.any { owner -> NativeGcMetadata(graph).isCardWrite(address, owner.pointer,
                    8L + 4L * (owner.length ?: 0)) }) continue
            val destPointer = graph.pointer(address, Location.Register(dest.base))
            if (destPointer != null && destPointer.origins.none { it in allocated.pointer.origins } &&
                destPointer.encoding == Encoding.ADDRESS && dest.index == null && dest.offset >= 0) {
                if (destPointer.origins.all { it is Origin.ImageObject }) continue
                if (allocation(destPointer, address) != null) continue
            }
            return false
        }
        return true
    }

    private data class FormatInputs(val format: Pointer, val array: Pointer)

    private val contracts = HashMap<Long, FormatInputs?>()

    /** Follow the actual wrapper chain, retaining constants introduced by specialized bodies. */
    private fun formatContract(target: Long, active: Set<Long> = emptySet()): FormatInputs? {
        if (contracts.containsKey(target)) return contracts[target]
        if (target in active || active.size >= 6) return null
        val body = nativeFlow(target, entryArguments = true) ?: return null
        val forwarded = ArrayList<FormatInputs>()
        for (insn in body.instructions.values) {
            if (insn.op != "call") continue
            val destination = NativeValueFlow.number(insn.args.first()) ?: continue
            val calledName = name(destination)
            val nested = when (calledName) {
                "java.util.Formatter.format" -> FormatInputs(Pointer(setOf(Origin.Argument("rdx")), Encoding.ADDRESS),
                    Pointer(setOf(Origin.Argument("rcx")), Encoding.ADDRESS))
                "java.io.PrintStream.format", "java.io.PrintStream.implFormat", "java.io.PrintStream.printf" ->
                    formatContract(destination, active + target) ?: return null
                else -> continue
            }
            fun actual(pointer: Pointer): Pointer? {
                if (pointer.encoding != Encoding.ADDRESS) return null
                return when (val origin = pointer.origins.singleOrNull()) {
                    is Origin.Argument -> body.pointer(insn.address, Location.Register(origin.register))
                    is Origin.ImageObject -> pointer
                    else -> null
                }
            }
            val format = actual(nested.format) ?: return null
            val array = actual(nested.array) ?: return null
            forwarded.add(FormatInputs(format, array))
        }
        val result = forwarded.distinct().singleOrNull()
        contracts[target] = result
        return result
    }

    private data class ActualFormatInputs(val format: Pointer, val array: Pointer?)

    private fun formatInputs(call: CallStmt): ActualFormatInputs? {
        val graph = flow ?: return null
        val contract = formatContract(call.insn.target) ?: return null
        // This implementation handles the overload without an explicit Locale argument.
        if (contract.array != Pointer(setOf(Origin.Argument("rdx")), Encoding.ADDRESS)) return null
        fun actual(pointer: Pointer): Pointer? {
            if (pointer.encoding != Encoding.ADDRESS) return null
            return when (val origin = pointer.origins.singleOrNull()) {
                is Origin.Argument -> graph.pointer(call.insn.addr, Location.Register(origin.register))
                is Origin.ImageObject -> pointer
                else -> null
            }
        }
        return ActualFormatInputs(actual(contract.format) ?: return null, actual(contract.array))
    }

    private val callStackInputs = HashMap<Long, Set<Location.Stack>?>()

    internal fun stackInputs(target: Long, active: Set<Long> = emptySet()): Set<Location.Stack>? {
        if (callStackInputs.containsKey(target)) return callStackInputs[target]
        // These SubstrateForeignCallTarget(stubCallingConvention=true) contracts have
        // zero stack arguments: allocation takes one/two register arguments, safepoint
        // and stack-overflow throwers take none. Saving roots is not a Java argument use.
        val tName = name(target)
        if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(tName) ||
            io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isAnySafepoint(tName) ||
            tName in setOf(
                "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
                "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError")) return emptySet()
        // Enterprise retains the object result in rax across this register-save stub.
        // Its enclosing runtime class is obfuscated; the exported entry name is stable.
        val targetName = name(target).orEmpty()
        if (targetName.startsWith("com.oracle.svm.enterprise.core.") &&
            targetName.substringAfterLast('.') == "enterSlowPathSafepointCheckObject") return emptySet()
        if (target in active || active.size >= 8) return null
        val body = nativeFlow(target) ?: return null
        val inputs = NativeAllocationLifetime.callerStackReads(body, exceptionExit = {
            name(it) in setOf(
                "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters",
                "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithCalleeSavedRegisters")
        }) { stackInputs(it, active + target) }
        callStackInputs[target] = inputs
        return inputs
    }

    private fun noLaterUse(allocated: Allocation, call: Long): Boolean {
        val graph = flow ?: return false
        return NativeAllocationLifetime(graph) { stackInputs(it) }.noReadAfter(call, allocated.pointer.origins)
    }

    private fun noArrayPayloadReads(allocated: Allocation, call: Long): Boolean {
        val graph = flow ?: return false
        return NativeAllocationLifetime(graph).noPayloadRead(allocated.births, call, allocated.pointer)
    }

    private data class ArgumentProof(val expression: String, val boxed: Allocation? = null,
        val payload: Long? = null, val capture: String? = null, val type: String? = null,
        val captureAt: Long? = null, val immutableSource: Allocation? = null, val requiredDefinition: Long? = null)

    private var captureSequence = 0
    private fun captureName(statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): String {
        while (true) {
            val name = "formatArg${++captureSequence}"
            if (statements.values.none { Regex("\\b${Regex.escape(name)}\\b").containsMatchIn(it.brief()) }) return name
        }
    }

    private fun pointerExpression(pointer: Pointer, statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): String? =
        when (val origin = pointer.origins.singleOrNull()) {
            is Origin.Call -> (statements[origin.address] as? CallStmt)?.let { "ret_${it.retValue.sequence}" }
            is Origin.ImageObject -> method.binaryFile.getInstanceFromHeap(origin.offset)?.value?.toString()
            else -> null
        }

    private fun stringLengthExpression(number: NativeScalarFlow.Value,
        statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): Pair<String, Allocation>? {
        val graph = flow ?: return null
        val atom = number.atom ?: return null
        if (number.offset != 0 || atom.alternatives.isNotEmpty()) return null
        val length = NativeStringLength(graph).match(atom.address) ?: return null
        val image = length.owner.origins.singleOrNull() as? Origin.ImageObject
        val isString = image?.let { method.binaryFile.heapObjectClassName(it.offset) == "java.lang.String" } == true ||
            statements.values.filterIsInstance<CallStmt>().any { call ->
                val name = call.methodName.substringBefore('(')
                if (!name.startsWith("java.lang.String.")) return@any false
                val methods = String::class.java.declaredMethods.filter { it.name == name.substringAfterLast('.') }
                if (methods.isEmpty() || methods.any { java.lang.reflect.Modifier.isStatic(it.modifiers) }) return@any false
                graph.pointer(call.insn.addr, Location.Register("rdi")) == length.owner
            }
        if (!isString) return null
        val receiver = pointerExpression(length.owner, statements) ?: return null
        return "$receiver.length()" to Allocation(length.owner, "java.lang.String", null, setOf(length.address), emptySet())
    }

    /** The native value may disappear only after its one consumed store or a killing write. */
    private fun onlyConsumedAt(definition: Long, register: String, store: Long, end: Long): Boolean {
        val graph = flow ?: return false
        val todo = ArrayDeque<Long>()
        todo.addAll(graph.successors[definition].orEmpty())
        val seen = HashSet<Long>()
        while (todo.isNotEmpty()) {
            val address = todo.removeLast()
            if (address == end || !seen.add(address)) continue
            val insn = graph.instructions.getValue(address)
            if (insn.op == "call") {
                if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(name(NativeValueFlow.number(insn.args.first())))) return false
                continue
            }
            val effect = InsnWriteEffects.of(insn.mnemonic, insn.operands, false) ?: return false
            if (register in effect.reads && address != store) return false
            if (register in effect.writes) continue
            todo.addAll(graph.successors[address].orEmpty())
        }
        return true
    }

    private fun arrayReferenceArgument(store: Long, call: CallStmt,
        statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): ArgumentProof? {
        val graph = flow ?: return null
        val register = NativeValueFlow.register(graph.instructions.getValue(store).args.last()) ?: return null
        val load = graph.reaching(store, register).singleOrNull()?.let { graph.instructions[it] } ?: return null
        if (load.op != "mov") return null
        val memory = NativeValueFlow.memory(load.args.last()) ?: return null
        if (memory.bytes != 4 || memory.index == null || memory.scale != 4 || memory.offset != 8L) return null
        val statement = statements[load.address] as? io.vlinx.image.analyzer.ir1.stmt.AssignStmt ?: return null
        val raw = statement.insn.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceFieldInfo ?: return null
        val arrayType = (raw.instance as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo)?.name
            ?: raw.instance.className
        if (!arrayType.startsWith("[L") && !arrayType.startsWith("[[")) return null
        val expected = method.splitRegisterNames[load.address]?.get(register.name) ?: register.name
        if (statement.variable.toString() != expected) return null
        if (!onlyConsumedAt(load.address, register.name, store, call.insn.addr)) return null
        val source = statement.value?.toString() ?: return null
        return ArgumentProof(captureName(statements), capture = source, type = "Object", captureAt = load.address)
    }

    private fun arrayLabel(allocated: Allocation, statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): String? {
        val graph = flow ?: return null
        val pattern = Regex("Class\\{${Regex.escape(allocated.className)}}_\\d+")
        val aliases = graph.instructions.values.mapNotNull { insn ->
            if (insn.op != "mov") return@mapNotNull null
            val destination = NativeValueFlow.register(insn.args.first()) ?: return@mapNotNull null
            val value = graph.pointer(insn.address + insn.size, destination) ?: return@mapNotNull null
            if (value.encoding != Encoding.ADDRESS || value.origins.any { it !in allocated.pointer.origins }) return@mapNotNull null
            insn.address
        }
        return (allocated.births + aliases).flatMap { address ->
            val original = method.getCFGNodes().flatMap { node -> node.value.insns.filter { it.addr == address }.map { it.brief() } }
            (original + statements[address]?.brief().orEmpty()).flatMap { text -> pattern.findAll(text).map { it.value }.toList() }
        }.distinct().singleOrNull()
    }

    private fun floatingExpression(before: Long, operand: String,
        statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>, depth: Int = 0, evaluationSite: Long? = null): String? {
        val graph = flow ?: return null
        if (depth > 12) return null
        val register = NativeValueFlow.register(operand)
        if (register != null) {
            val insn = graph.reaching(before, register).singleOrNull()?.let { graph.instructions[it] } ?: return null
            val op = insn.op.removePrefix("v")
            if (op in setOf("movsd", "movapd")) return floatingExpression(insn.address, insn.args.last(), statements, depth + 1, evaluationSite ?: insn.address)
            val symbol = when (op) { "addsd" -> "+"; "subsd" -> "-"; "mulsd" -> "*"; "divsd" -> "/"; else -> return null }
            val left = if (insn.args.size == 3) insn.args[1] else insn.args[0]
            val a = floatingExpression(insn.address, left, statements, depth + 1, evaluationSite ?: insn.address) ?: return null
            val b = floatingExpression(insn.address, insn.args.last(), statements, depth + 1, evaluationSite ?: insn.address) ?: return null
            return "($a $symbol $b)"
        }
        val memory = NativeValueFlow.memory(operand) ?: return null
        if (memory.bytes != 8 || memory.index != null) return null
        if (memory.base == "rip") {
            val insn = graph.instructions[before] ?: return null
            val bytes = method.binaryFile.readMemory(before + insn.size + memory.offset, 8)
            if (bytes.size != 8) return null
            val value = java.nio.ByteBuffer.wrap(bytes).order(java.nio.ByteOrder.LITTLE_ENDIAN).double
            return value.takeIf { it.isFinite() }?.toString()
        }
        if (memory.offset < 8 || (memory.offset - 8) % 8 != 0L) return null
        // A mutable array read cannot be moved across intervening instructions.
        if (before != evaluationSite) return null
        val pointer = graph.pointer(before, Location.Register(memory.base)) ?: return null
        val allocated = allocation(pointer, before) ?: return null
        if (allocated.className != "[D" || allocated.length == null) return null
        val index = (memory.offset - 8) / 8
        if (index >= allocated.length) return null
        val label = arrayLabel(allocated, statements) ?: return null
        return "$label[$index]"
    }

    private fun sourceExpression(store: Long, statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): String? {
        val graph = flow ?: return null
        val operand = graph.instructions.getValue(store).args.last()
        val register = NativeValueFlow.register(operand) ?: return null
        val expected = method.splitRegisterNames[store]?.get(register.name) ?: register.name
        val statement = statements[store] ?: return null
        val value = when (statement) {
            is io.vlinx.image.analyzer.ir1.stmt.AssignStmt -> statement.value?.toString()
            is io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt -> statement.brief().substringAfter(" = ", "")
            else -> null
        } ?: return null
        return expected.takeIf { value.trim() == expected }
    }

    private fun stableSpillExpression(site: Long, operand: String, call: Long,
        statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): Pair<String, Long>? {
        val graph = flow ?: return null
        val scalar = NativeScalarFlow(graph)
        for (insn in graph.instructions.values) {
            val destination = NativeValueFlow.stack(insn.args.firstOrNull().orEmpty()) ?: continue
            if (destination.bytes != 8 || graph.reaching(call, destination) != setOf(insn.address)) continue
            if (!scalar.sameBits(site, operand, call, insn.args.first())) continue
            val stmt = statements[insn.address] as? io.vlinx.image.analyzer.ir1.stmt.AssignStmt ?: continue
            val raw = "sp_${destination.offset}"
            val expected = method.splitRegisterNames[insn.address]?.get(raw) ?: raw
            if (stmt.variable.toString() == expected) return expected to insn.address
        }
        return null
    }

    private fun argumentAt(store: Long, call: CallStmt, statements: Map<Long, io.vlinx.image.analyzer.ir1.stmt.IR1Stmt>): ArgumentProof? {
        val graph = flow ?: return null
        val reg = NativeValueFlow.register(graph.instructions.getValue(store).args.last()) ?: return null
        val value = graph.pointer(store, reg) ?: return arrayReferenceArgument(store, call, statements)
        if (value.encoding != Encoding.COMPRESSED_REFERENCE) return null
        val fresh = value.origins.filterTo(linkedSetOf()) { it is Origin.Call || it is Origin.ThreadLocalLoad }
        val boxed = allocation(Pointer(fresh, Encoding.ADDRESS), store)
        if (boxed != null && boxed.className in setOf("java.lang.Integer", "java.lang.Double")) {
            val type = if (boxed.className == "java.lang.Double") "double" else "int"
            val payload = graph.fieldWrites(store, boxed.pointer, if (type == "double") 8 else 4,
                if (type == "double") 8 else 4, boxed.births)
            val site = payload.sites.singleOrNull()?.takeIf { payload.missing.isEmpty() } ?: return null
            val source = sourceExpression(site, statements)
            val operand = graph.instructions.getValue(site).args.last()
            val scalar = NativeScalarFlow(graph)
            val caches = value.origins.filterIsInstance<Origin.ImageArrayElement>()
            if (fresh.size + caches.size != value.origins.size) return null
            if (type == "int") {
                val number = scalar.value(site, operand) ?: return null
                if (caches.any { integerCacheValue(it) != number }) return null
                if (source != null && scalar.value(store, operand) == number && scalar.value(call.insn.addr, operand) == number) {
                    return ArgumentProof(source, boxed, site, type = type)
                }
                val length = stringLengthExpression(number, statements) ?: return null
                return ArgumentProof(length.first, boxed, site, type = type, immutableSource = length.second)
            }
            if (caches.isNotEmpty()) return null
            if (source != null && scalar.sameBits(site, operand, call.insn.addr, operand)) {
                return ArgumentProof(source, boxed, site, type = type)
            }
            // A capture at the unique shared payload store keeps the exact double even if the
            // physical register is repurposed before printf. Both allocation paths execute it.
            stableSpillExpression(site, operand, call.insn.addr, statements)?.let { (name, definition) ->
                return ArgumentProof(name, boxed, site, type = type, requiredDefinition = definition)
            }
            val captureAt = site
            val expression = source ?: run {
                val sourceReg = NativeValueFlow.register(operand) ?: return null
                val producer = graph.reaching(site, sourceReg).singleOrNull() ?: return null
                // Reuse the existing payload statement's position. There must be no
                // intervening instruction between this computation and its capture.
                if (producer + graph.instructions.getValue(producer).size != site) return null
                val consumed = onlyConsumedAt(producer, sourceReg.name, site, call.insn.addr)
                val restored = floatingExpression(site, operand, statements)
                if (!consumed) return null
                restored ?: return null
            }
            val capture = captureName(statements)
            return ArgumentProof(capture, boxed, site, expression, type, captureAt)
        }
        return when (val origin = value.origins.singleOrNull()) {
            is Origin.Call -> {
                val producingCall = statements[origin.address] as? CallStmt ?: return null
                ArgumentProof("ret_${producingCall.retValue.sequence}")
            }
            is Origin.ImageObject -> method.binaryFile.getInstanceFromHeap(origin.offset)?.value?.toString()?.let { ArgumentProof(it) }
            else -> null
        }
    }

    /** Scalar SSE operations define the Java floating-point type; XMM register names alone do not. */
    private fun restoreScalarFloatTypes() {
        val graph = flow ?: return
        val hints = HashMap<String, MutableSet<String>>()
        for (insn in graph.instructions.values) {
            val op = insn.op.removePrefix("v")
            val type = when (op) {
                "movsd", "addsd", "subsd", "mulsd", "divsd", "sqrtsd", "minsd", "maxsd", "ucomisd", "comisd" -> "double"
                "movss", "addss", "subss", "mulss", "divss", "sqrtss", "minss", "maxss", "ucomiss", "comiss" -> "float"
                else -> continue
            }
            for (operand in insn.args) {
                val register = NativeValueFlow.register(operand)
                val slot = NativeValueFlow.stack(operand)
                val raw = when {
                    register != null && register.name.startsWith("xmm") -> register.name
                    slot != null -> "sp_${slot.offset}"
                    else -> continue
                }
                val name = method.splitRegisterNames[insn.address]?.get(raw) ?: raw
                hints.getOrPut(name) { linkedSetOf() }.add(type)
            }
        }
        for (node in method.getCFGNodes()) for (stmt in node.value.getStmts()) {
            if (stmt !is io.vlinx.image.analyzer.ir1.stmt.AssignStmt) continue
            val type = hints[stmt.variable.toString()]?.singleOrNull() ?: continue
            stmt.variable.type = type
        }
    }

    fun rewrite() {
        val graph = flow ?: return
        val blocks = method.getCFGNodes().map { it.value }.distinct()
        val statements = blocks.flatMap { it.getStmts().asSequence().toList() }.associateBy { it.insn.addr }
        for (stmt in statements.values) {
            val call = stmt.insn as? io.vlinx.image.analyzer.ir0.insn.CallInsn ?: continue
            val callee = call.getMethodName().substringBefore('(')
            val argument = call.paramMap.entries.singleOrNull {
                NativeValueFlow.register(it.key.location.toString())?.name == "rsi"
            }?.value?.toString() ?: continue
            if (callee !in setOf("java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln", "java.io.PrintStream.println") ||
                !argument.startsWith("Class{java.lang.String}_")) continue
            val strings = NativeConstantHeap(graph, { hub -> method.binaryFile.resolveClassNameFromHubOffset(hub) }, { target -> name(target) },
                { pointer, before -> allocation(pointer, before)?.className == "java.lang.String" })
            val proved = strings.emptyString(call.addr, "rsi")
            if (!proved) continue
            val rewritten = stmt.brief().replace(argument, "\"\"")
            when (stmt) {
                is CallStmt -> { stmt.rewriteBrief(rewritten); if (stmt.arguments.size >= 2) stmt.arguments[1] = "\"\"" }
                is io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt -> stmt.rewriteBrief(rewritten)
                else -> continue
            }
            io.vlinx.logging.Logger.INFO("  Native constant String recovered at ${call.addr.toString(16)}")
        }
        for (call in statements.values.filterIsInstance<CallStmt>()) {
            val callee = call.methodName.substringBefore('(')
            if (callee == "com.oracle.svm.core.graal.snippets.SubstrateAllocationSnippets.newMultiArrayStub") {
                val rank = constant(call.insn.addr, "rsi")?.toInt()
                if (rank != null && NativeArrayDimensions.hasElementAccess(graph, call.insn.addr)) {
                    call.insn.multiArrayDimensions = NativeArrayDimensions.prove(graph, call.insn.addr, rank)
                        ?: NativeArrayDimensions.expressions(graph, call.insn.addr, rank) { at, operand ->
                            NativeValueFlow.number(operand)?.takeIf { it in Int.MIN_VALUE.toLong()..0xffffffffL }
                                ?.toInt()?.toString() ?: run {
                                val entry = NativeScalarEntry.origin(graph, at, operand, 4)
                                val location = when (entry) {
                                    is Location.Register -> entry.name
                                    is Location.Stack -> "dword ptr [rsp + ${entry.offset}]"
                                    else -> null
                                }
                                val index = method.entryParameterTypes.keys.indexOf(location)
                                if (index >= 0 && method.entryParameterTypes[location] == "int") "arg$index" else null
                            }
                        }
                }
            }
            if (callee !in setOf("java.io.PrintStream.format", "java.io.PrintStream.printf", "java.io.PrintStream.implFormat")) continue
            val inputs = formatInputs(call) ?: continue
            val fmt = inputs.format.origins.singleOrNull() as? Origin.ImageObject ?: continue
            if (method.binaryFile.heapObjectClassName(fmt.offset) != "java.lang.String") continue
            val receiver = graph.pointer(call.insn.addr, Location.Register("rdi")) ?: continue
            val receiverObject = receiver.origins.singleOrNull() as? Origin.ImageObject ?: continue
            if (method.binaryFile.heapObjectClassName(receiverObject.offset) != "java.io.PrintStream") continue
            val receiverValue = method.binaryFile.getInstanceFromHeap(receiverObject.offset)?.value ?: continue
            val formatValue = method.binaryFile.getInstanceFromHeap(fmt.offset)?.value ?: continue
            val arrayIndex = call.insn.paramMap.keys.indexOfFirst { NativeValueFlow.register(it.location.toString())?.name == "rdx" }
            val arrayValue = call.arguments.getOrNull(arrayIndex) ?: continue
            if (!call.brief().contains("$callee(")) continue
            val prefix = call.brief().substringBefore("$callee(")
            val publicCallee = if (callee == "java.io.PrintStream.implFormat") {
                val api = method.getInlineStackAt(call.insn.addr)?.lastOrNull {
                    it.className == "java.io.PrintStream" && it.methodName in setOf("printf", "format")
                }?.methodName ?: continue
                "java.io.PrintStream.$api"
            } else callee
            call.arguments.clear()
            call.arguments.addAll(listOf(receiverValue, formatValue, arrayValue))
            call.rewriteBrief("$prefix$publicCallee(${call.arguments.joinToString(", ")})")
            // The wrapper ABI and public inline frame suffice to restore the call even if
            // an exceptional merge prevents identifying its array allocation.
            val alloc = inputs.array?.let { allocation(it, call.insn.addr) } ?: continue
            if (alloc.className != "[Ljava.lang.Object;" || alloc.length == null) continue
            val stores = (0 until alloc.length).map { index -> graph.fieldWrites(call.insn.addr,
                alloc.pointer, 8L + 4L * index, 4, alloc.births) }
            if (stores.any { it.missing.isNotEmpty() || it.sites.size != 1 }) continue
            val sites = stores.map { it.sites.single() }
            val arguments = sites.map { argumentAt(it, call, statements) }
            if (arguments.any { it == null }) continue
            val proofs = arguments.filterNotNull()
            val construction = alloc.initialization + sites + proofs.flatMap { it.boxed?.initialization.orEmpty() } + proofs.mapNotNull { it.payload }
            if (!unchanged(alloc, call.insn.addr, construction) || !noLaterUse(alloc, call.insn.addr) || !noArrayPayloadReads(alloc, call.insn.addr)) continue
            if (proofs.any { it.boxed != null && !unchanged(it.boxed, call.insn.addr, construction, listOf(alloc)) }) continue
            // Expanding the array need not consume a still-live boxing construction. A stable
            // scalar can be passed directly while its original box payload store stays intact.
            val consumedPayloads = proofs.filter { it.boxed == null ||
                (noLaterUse(it.boxed, call.insn.addr) && noArrayPayloadReads(it.boxed, call.insn.addr)) }.toSet()
            if (proofs.any { it !in consumedPayloads && it.capture != null }) continue
            if (proofs.any { it.immutableSource != null && !unchanged(it.immutableSource, call.insn.addr, construction, listOf(alloc)) }) continue
            call.arguments.clear()
            call.arguments.add(receiverValue)
            call.arguments.add(formatValue)
            call.arguments.addAll(proofs.map { it.expression })
            call.rewriteBrief("$prefix$publicCallee(${call.arguments.joinToString(", ")})")
            method.consumedVarargsStores.addAll(sites)
            proofs.mapNotNull { it.requiredDefinition }.forEach { statements[it]?.removable = false }
            for (proof in consumedPayloads) {
                val site = proof.captureAt ?: proof.payload ?: continue
                if (proof.capture == null) {
                    method.consumedVarargsStores.add(site)
                } else {
                    proof.payload?.takeIf { it != site }?.let { method.consumedVarargsStores.add(it) }
                    val variable = io.vlinx.image.analyzer.ir1.variable.UnresolvedVariable(proof.type!!, proof.expression)
                    val original = method.getAsmInsnByAddr(site)
                    val insn = io.vlinx.image.analyzer.ir0.insn.AssignInsn(site, variable, proof.capture, proof.type == "double", original)
                    val capture = io.vlinx.image.analyzer.ir1.stmt.AssignStmt(variable, proof.capture, true, insn)
                    for (block in blocks) if (block.getStmt(site) != null) block.addStmt(capture)
                }
            }
        }
        // Scalar instruction types are independent of whether a format array was expanded.
        restoreScalarFloatTypes()
    }

    companion object {
        private const val SLOW_INSTANCE = "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance"
        private const val SLOW_ARRAY = "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray"
    }
}
