package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.util.ClassNameUtils

/** 被调方法的 Java 签名。params 不含接收者；实参位置按 Java 调用约定排列。 */
data class CoreSignature(val owner: String, val name: String, val params: List<String>, val returnType: String,
                         val isStatic: Boolean, val isPublic: Boolean, val descriptor: String = "",
                         val nativeLocations: List<Loc>? = null) {
    /** 按调用约定：整数/引用依次用 rdi..r9，浮点依次用 xmm0..7；实例方法的接收者占第一个整数位 */
    /**
     * SVM 的 Java 调用约定：整数/引用依次用 6 个通用寄存器，浮点依次用 xmm0-7，放不下的按参数顺序
     * 放在栈上，每个占 8 字节；在调用方，第 k 个栈上实参位于 rsp + 8 + 8k(rsp + 0 留给返回地址之下的对齐)。
     */
    fun locations(abi: TargetAbi, stackBase: Long = abi.defaultStackParamBase): List<Pair<Loc, String>> {
        nativeLocations?.let { locations ->
            require(isStatic && locations.size == params.size)
            return locations.mapIndexed { i, loc ->
                (if (loc is Loc.Slot) Loc.Slot(loc.offset + stackBase - abi.defaultStackParamBase) else loc) to params[i]
            }
        }
        val general = abi.javaIntParams
        val fpRegs = abi.javaFpParams
        var gp = 0; var fp = 0; var stack = 0
        val out = ArrayList<Pair<Loc, String>>()
        if (!isStatic) out.add(Loc.Reg(general[gp++]) to owner)
        for (t in params) {
            val floating = t == "float" || t == "double"
            val reg = if (floating) (if (fp < fpRegs.size) fpRegs[fp++] else null) else (if (gp < general.size) general[gp++] else null)
            out.add((reg?.let { Loc.Reg(it) } ?: Loc.Slot(stackBase + 8L * stack++)) to t)
        }
        return out
    }

    fun locations(stackBase: Long, abi: TargetAbi): List<Pair<Loc, String>> = locations(abi, stackBase)

    fun locations(stackBase: Long): List<Pair<Loc, String>> = locations(TargetAbi.current(), stackBase)

    fun locations(): List<Pair<Loc, String>> = locations(TargetAbi.current())
}

/**
 * 签名来源只有两种事实：JDK 类文件里的方法形态(PlatformMethodLines)，
 * 重载按被调方法在镜像里记录的源码行号选择；以及拼接助手方法名里的配方。
 */
object Signatures {
    private val cache = HashMap<Pair<BinaryFile, Long>, CoreSignature?>()
    private val constantReturnTypes = HashMap<Pair<BinaryFile, Long>, String?>()
    private val declaredSignatures = HashMap<Pair<BinaryFile, Long>, CoreSignature?>()

    private val activeDeclared = ThreadLocal.withInitial { HashSet<Pair<BinaryFile, Long>>() }
    private val activeAt = ThreadLocal.withInitial { HashSet<Pair<BinaryFile, Long>>() }

    /** Independent declaration evidence, never the result of argument inference.
     * A forwarded parameter may use this upper bound when no caller supplied a
     * concrete type. Keeping it separate prevents Object from erasing later facts. */
    internal fun declaredSignature(binary: BinaryFile, target: Long): CoreSignature? {
        val key = binary to target
        synchronized(declaredSignatures) {
            if (declaredSignatures.containsKey(key)) return declaredSignatures[key]
        }
        val active = activeDeclared.get()
        if (!active.add(key)) return null
        val declared = try {
            val info = binary.svmMapping().getMethodInfo(target)
            if (info == null || info.methodName.startsWith("<") || !isUserClass(binary, info.className)) null
            else EncodedReflectionSignatures.of(binary).signature(target, info.className, info.methodName)
                ?: runtimeSignature(binary, target, info.className, info.methodName)
                ?: if (target in Hubs.of(binary).virtualMethods)
                    jdkOverride(binary, target, info.className, info.methodName)?.copy(owner = info.className)
                else null
        } finally {
            active.remove(key)
        }
        synchronized(declaredSignatures) {
            declaredSignatures.putIfAbsent(key, declared)
            return declaredSignatures[key]
        }
    }

    internal fun declaredReferenceParameter(binary: BinaryFile, target: Long, index: Int): String? {
        val type = declaredSignature(binary, target)?.locations(TargetAbi.of(binary))?.getOrNull(index)?.second ?: return null
        return type.takeUnless { it in ProgramFacts.PRIMITIVE || it in setOf("?", "?u", "ref?", "any", "const", "null", "void") }
    }

    private fun runtimeSignature(binary: BinaryFile, target: Long, owner: String, name: String): CoreSignature? {
        val methods = RuntimeDependencies.methods(binary, owner) ?: return null
        if (methods.none { it.name == name }) return null
        val abi = TargetAbi.of(binary)
        val reads = entryReads(binary, target)
        val mapping = binary.svmMapping()
        val lines = mapping.getAllInlineContextsForRange(target, mapping.getNextMethodAddr(target)).values
            .mapNotNull { it.lastOrNull()?.takeIf { frame -> frame.className == owner &&
                frame.methodName == name && frame.sourceLineNumber > 0 }?.sourceLineNumber }.toSet()
        val signature = if (name == "<init>") {
            ((if (reads == null) null else RuntimeMethodSignatures.constructor(owner, methods, lines, false, minLines = 1, allowNonPublic = true) {
                exactRuntimeConstructorAbi(it, reads, abi)
            }) ?: if (reads != null && lines.isNotEmpty()) {
                val physical = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)?.let { entryReads(it, abi) }
                if (physical != null) RuntimeMethodSignatures.constructor(owner, methods, lines, false, minLines = 1, allowNonPublic = true) {
                    exactRuntimeConstructorAbi(it, physical, abi) && matches(it, reads, abi)
                } else null
            } else null)
                ?: if (reads != null && lines.isNotEmpty() &&
                    methods.count { it.name == "<init>" && (it.access and 0x0408) == 0 && it.sourceLines.containsAll(lines) } == 1
                ) {
                    // Unique constructor in the verified JAR whose line numbers match native inline frames,
                    // even when GraalVM omitted reading a constant-folded parameter (e.g. null or HttpStatus.OK).
                    RuntimeMethodSignatures.constructor(owner, methods, lines, false, minLines = 1, allowNonPublic = true) {
                        matches(it, reads, abi)
                    }
                } else null
        } else {
            (if (reads != null) RuntimeMethodSignatures.select(owner, name, methods, lines, minLines = 1, allowNonPublic = true) { matches(it, reads, abi) } else null)
                ?: if (target in Hubs.of(binary).virtualMethods) {
                    // Vtable membership proves this is a non-static instance method. When `entryReads` is
                    // unavailable (e.g. synchronized/CAS library bodies) or constant-folded parameters make
                    // register filtering noisy, unique line-number membership in the verified JAR bytecode
                    // independently proves the exact non-static overload.
                    val rawNonStatic = methods.filter {
                        it.name == name && (it.access and 0x0408) == 0 &&
                            (lines.isEmpty() || it.sourceLines.containsAll(lines))
                    }
                    val nonStatic = rawNonStatic.filter { (it.access and 0x1040) == 0 }.ifEmpty { rawNonStatic }
                    val uniqueByLines = if (lines.isNotEmpty()) {
                        nonStatic.filter { (it.access and 0x0001) != 0 }.singleOrNull() ?: nonStatic.singleOrNull()
                    } else null
                    if (uniqueByLines != null) {
                        fromDescriptor(owner, name, uniqueByLines.descriptor, false, (uniqueByLines.access and 0x0001) != 0)
                    } else if (reads != null) {
                        val abiOk = nonStatic.mapNotNull { m ->
                            val sig = fromDescriptor(owner, name, m.descriptor, false, (m.access and 0x0001) != 0)
                            if (matches(sig, reads, abi)) m to sig else null
                        }
                        abiOk.singleOrNull()?.second ?: if (abiOk.size > 1) {
                            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)
                            val directCallees = LinkedHashSet<Pair<String, String>>()
                            flow?.instructions?.values?.forEach { ins ->
                                if (io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isCall(ins) ||
                                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isUnconditionalJump(ins)) {
                                    (io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.callTarget(ins)
                                        ?: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.branchTarget(ins))
                                        ?.let(mapping::getMethodInfo)
                                        ?.takeIf { !it.className.startsWith("com.oracle.svm.") }
                                        ?.let { directCallees.add(it.className to it.methodName) }
                                }
                            }
                            mapping.getAllInlineContextsForRange(target, mapping.getNextMethodAddr(target)).values.forEach { st ->
                                st.dropLast(1).forEach { f ->
                                    if (!f.className.startsWith("com.oracle.svm.") && !(f.className == owner && f.methodName == name)) {
                                        directCallees.add(f.className to f.methodName)
                                    }
                                }
                            }
                            if (directCallees.isEmpty()) null else {
                                val byCallees = abiOk.filter { (m, _) ->
                                    val invoked = m.instructions.mapNotNull { ins ->
                                        if (ins.opcode in 182..185) ins.member?.let { it.owner to it.name } else null
                                    }.toSet()
                                    directCallees.any { it in invoked }
                                }
                                byCallees.filter { it.second.isPublic }.singleOrNull()?.second
                                    ?: byCallees.singleOrNull()?.second
                            }
                        } else null
                    } else null
                } else null
        }
        return signature?.also { RuntimeDependencies.recordBinding(binary, target, it, lines,
            if (name == "<init>") "constructor" else "method") }
    }

    private fun exactRuntimeConstructorAbi(signature: CoreSignature, reads: Map<String, EntryRead>, abi: TargetAbi = TargetAbi.current()): Boolean =
        signature.locations(abi.defaultStackParamBase, abi).all { it.first is Loc.Reg } &&
            signature.locations(abi.defaultStackParamBase, abi).map { (it.first as Loc.Reg).name }.toSet() == reads.keys && matches(signature, reads, abi)
    private val gcEntryReferences = HashMap<Pair<BinaryFile, Long>, Set<Loc>>()
    internal fun gcEntryReferences(binary: BinaryFile, target: Long): Set<Loc> =
        gcEntryReferences.getOrPut(binary to target) {
            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)
                ?: return@getOrPut emptySet()
            val abi = TargetAbi.of(binary)
            try { EntryGcReferences.prove(flow, SsaBuilder(flow, abi).build(), abi, binary.svmMapping()::stackObjectReferencesAt) }
            catch (_: Exception) { emptySet() }
        }
    private val mainOwners = java.util.WeakHashMap<BinaryFile, String>()
    private data class RawUserKey(val binary: BinaryFile, val target: Long, val receiver: Boolean,
                                  val forwarded: Map<String, Set<Int>>)
    private val rawUsers = HashMap<RawUserKey, Pair<List<String>, String?>?>()
    private val floatingWidths = HashMap<Pair<BinaryFile, Long>, Int?>()
    private val referenceReturns = HashMap<Pair<BinaryFile, Long>, String?>()

    private fun referenceReturnType(binary: BinaryFile, target: Long): String? = synchronized(referenceReturns) {
        val key = binary to target
        if (referenceReturns.containsKey(key)) return@synchronized referenceReturns[key]
        val flows = HashMap<Long, io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow?>()
        fun graph(address: Long) = flows.getOrPut(address) {
            binary.svmMapping().getMethodInfo(address)?.takeIf { isUserClass(binary, it.className) }?.let {
                io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, address)
            }
        }
        ReferenceReturns.type(target, { address ->
                val flow = graph(address)
                // All exits must be represented. A foreign jump may return a
                // different value; only verified runtime exits are exempt.
                if (flow == null || flow.instructions.values.any { i ->
                    i.op.startsWith("j") && i.args.firstOrNull()?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::number)
                        ?.let { it !in flow.instructions && io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.runtimeExit(
                            binary.svmMapping().getMethodName(it)?.substringBefore('(')) == null } != false
                }) null else SsaBuilder(flow, TargetAbi.of(binary)).build()
            }, { slot, start, range -> Hubs.of(binary).typeCheckTarget(slot, start, range) },
                { types -> ProgramFacts.common(binary, types) }, { address ->
                    graph(address)?.let { flow ->
                        val allocation = io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.forFlow(binary, flow)
                        val owner = allocation.returnedType()?.let(ClassNameUtils::descriptorToType)
                        // A caller can copy an encoded reference field without
                        // decoding it. Preserve producer-side storage evidence
                        // even when the producer body cannot yet be emitted.
                        if (owner != null && isUserClass(binary, owner)) {
                            val size = Hubs.of(binary).instanceSize(owner)
                            if (size != null) for (insn in flow.instructions.values) {
                                if (insn.op != "mov") continue
                                val memory = insn.args.firstOrNull()?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::memory) ?: continue
                                if (memory.index != null || memory.bytes != 4 || memory.offset < 4 || memory.offset > size - 4L) continue
                                val source = insn.args.lastOrNull()?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::register) ?: continue
                                val receiver = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(memory.base)
                                if (allocation.typeAt(insn.address, receiver)?.let(ClassNameUtils::descriptorToType) != owner) continue
                                val valueType = allocation.compressedTypeAt(insn.address, source)?.let(ClassNameUtils::descriptorToType) ?: continue
                                ProgramFacts.of(binary).recordFieldStore(owner, memory.offset, 4, valueType)
                            }
                        }
                        owner
                    }
                }).also { referenceReturns[key] = it }
    }

    private fun floatingReturnWidth(binary: BinaryFile, target: Long): Int? = synchronized(floatingWidths) {
        val key = binary to target
        if (floatingWidths.containsKey(key)) return@synchronized floatingWidths[key]
        val usages = HashMap<Long, Map<String, String>>()
        val width = FloatingReturns.forwardedWidth(target, { address ->
            val info = binary.svmMapping().getMethodInfo(address)
            if (info == null || !isUserClass(binary, info.className)) null else {
                val abi = TargetAbi.of(binary)
                val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, address)
                val ssa = flow?.let { SsaBuilder(it, abi).build() }
                ssa?.blocks?.values?.flatMap { it.stmts }?.filterIsInstance<Stmt.Return>()
                    ?.map { TargetAbi.fpReturn(it.env) ?: Expr.Unknown("floating return", 16) }
            }
        }, { address, loc ->
            val types = usages.getOrPut(address) { usageTypes(binary, address) }
            when (types[(loc as? Loc.Reg)?.name]) { "float" -> 4; "double" -> 8; else -> null }
        })
        floatingWidths[key] = width
        width
    }

    private fun constantReturnType(binary: BinaryFile, target: Long): String? = synchronized(constantReturnTypes) {
        val key = binary to target
        if (constantReturnTypes.containsKey(key)) return@synchronized constantReturnTypes[key]
        val type = ConstantReturns.type(target) { address ->
            val info = binary.svmMapping().getMethodInfo(address)
            if (info == null || !isUserClass(binary, info.className)) null else {
                val abi = TargetAbi.of(binary)
                val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, address)
                val ssa = flow?.let { SsaBuilder(it, abi).build() }
                if (ssa == null || ssa.unsupported.isNotEmpty()) null else ssa.blocks.values.flatMap { it.stmts }
                    .filterIsInstance<Stmt.Return>().map { TargetAbi.intReturn(it.env) ?: Expr.Unknown("return", 8) }
            }
        }
        constantReturnTypes[key] = type
        type
    }

    fun at(binary: BinaryFile, target: Long): CoreSignature? = synchronized(cache) {
        val key = binary to target
        // 用户方法的签名依赖跨方法事实，事实还在增长时不缓存
        val info = binary.svmMapping().getMethodInfo(target)
        val uncached = info != null && (isUserClass(binary, info.className) || info.className.startsWith("com.oracle.svm.core.code.Factory"))
        if (!uncached && cache.containsKey(key)) return cache[key]
        val active = activeAt.get()
        if (!active.add(key)) return null
        val resolved = try { resolve(binary, target) } finally { active.remove(key) }
        if (!uncached) cache[key] = resolved
        resolved
    }

    private fun resolve(binary: BinaryFile, target: Long): CoreSignature? {
        val mapping = binary.svmMapping()
        val info = mapping.getMethodInfo(target) ?: return null
        concatRecipe(info.className, info.methodName)?.let { return it }
        if (info.className == "com.oracle.svm.core.code.FactoryMethodHolder" || info.className == "com.oracle.svm.core.code.FactoryThrowMethodHolder")
            return factory(binary, target, info.methodName)
        runtimeSignature(binary, target, info.className, info.methodName)?.let { return it }
        jdkProxySignature(binary, target, info.className, info.methodName)?.let { return it }
        if (RuntimeDependencies.contains(binary, info.className)) return null
        if (isUserClass(binary, info.className)) return inferUser(binary, target, info.className, info.methodName)
        val jdk = PlatformJdk.homeFor(binary)
        val rawCandidates = (jdk?.let { PlatformMethodLines.methodsFromJdk(info.className, it) } ?: PlatformMethodLines.methods(info.className))
            .filter { it.name == info.methodName }
        val candidates = rawCandidates.filter { !it.isBridge }.ifEmpty { rawCandidates }
        if (candidates.isEmpty()) return null
        val sigs = candidates.map { fromDescriptor(info.className, info.methodName, it.descriptor, it.isStatic, it.isPublic) }
        if (sigs.size == 1) return sigs.single()
        // 重载：按被调方法入口实际读取的参数寄存器筛选
        val abi = TargetAbi.of(binary)
        val reads = entryReads(binary, target)
        val byRegisters = if (reads == null) sigs else sigs.filter { matches(it, reads, abi) }
        byRegisters.singleOrNull()?.let { return it }
        if (reads != null) byRegisters.filter { sig -> sig.locations(abi.defaultStackParamBase, abi).mapNotNull { (it.first as? Loc.Reg)?.name }.toSet() == reads.keys }.singleOrNull()?.let { return it }
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-debug ${info.qualifiedName} reads=$reads candidates=${sigs.map { it.params }} kept=${byRegisters.map { it.params }}")
        val lines = mapping.getAllInlineContextsForRange(target, mapping.getNextMethodAddr(target)).values
            .mapNotNull { it.lastOrNull()?.takeIf { f -> f.qualifiedName == info.qualifiedName && f.sourceLineNumber > 0 }?.sourceLineNumber }.toSet()
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-debug lines=$lines jdk=$jdk shapes=${candidates.filterIndexed { i, _ -> sigs[i] in byRegisters }.map { it.descriptor to it.lines }}")
        val kept = candidates.filterIndexed { i, _ -> sigs[i] in byRegisters }
        // 类文件与镜像的 JDK 版本一致(已核实)时，一个只属于某个重载的行号就足以确定它
        val shape = (if (jdk != null && lines.isNotEmpty() && lines.all { it > 0 }) kept.filter { it.lines.containsAll(lines) }.singleOrNull() else null)
            ?: PlatformMethodLines.select(kept, info.methodName, lines)
            ?: resolveJdkOverloadByBytecode(binary, target, info.className, info.methodName, jdk, kept)
            ?: return null
        return fromDescriptor(info.className, info.methodName, shape.descriptor, shape.isStatic, shape.isPublic)
    }

    /**
     * Bytecode-callee and BCI tie-breaker for JDK overloads when register ABI filtering leaves
     * multiple candidates and exact line-number matching fails (e.g. host JDK patch line shifts).
     * Proves the exact overload strictly from native direct callees + inline-frame BCIs matched
     * against each candidate's JDK bytecode instructions; fails closed unless uniquely proved.
     */
    private fun resolveJdkOverloadByBytecode(
        binary: BinaryFile,
        target: Long,
        owner: String,
        name: String,
        jdk: String?,
        kept: List<PlatformMethodLines.Shape>
    ): PlatformMethodLines.Shape? {
        if (kept.size <= 1) return kept.singleOrNull()
        val bcMethods = (jdk?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(owner, it) }
            ?: io.vlinx.image.analyzer.codegen.PlatformBytecode.methods(owner))
            .filter { it.name == name }
        if (bcMethods.isEmpty()) return null
        val paired = kept.mapNotNull { shape ->
            val bc = bcMethods.firstOrNull { m ->
                m.descriptor == shape.descriptor && ((m.access and 0x0008) != 0) == shape.isStatic
            } ?: return@mapNotNull null
            shape to bc
        }
        // Fail closed if any surviving candidate lacks bytecode for comparison.
        if (paired.size != kept.size) return null

        val mapping = binary.svmMapping()
        val hubs = Hubs.of(binary)
        val nextAddr = mapping.getNextMethodAddr(target)
        val contexts = mapping.getAllInlineContextsForRange(target, nextAddr)
        val observedBcis = LinkedHashSet<Int>()
        val bciCallees = LinkedHashSet<Pair<Int, Pair<String, String>>>()
        val directCalleeSet = LinkedHashSet<Pair<String, String>>()

        for (stack in contexts.values) {
            val outer = stack.lastOrNull()?.takeIf { it.className == owner && it.methodName == name } ?: continue
            if (outer.bci >= 0) observedBcis.add(outer.bci)
            if (stack.size >= 2) {
                val callee = stack[stack.size - 2]
                if (!callee.className.startsWith("com.oracle.svm.")) {
                    val pair = callee.className to callee.methodName
                    directCalleeSet.add(pair)
                    if (outer.bci >= 0) bciCallees.add(outer.bci to pair)
                }
            }
        }

        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)
        flow?.instructions?.values?.forEach { ins ->
            if (io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isCall(ins) ||
                io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isUnconditionalJump(ins)) {
                val calleeAddr = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.callTarget(ins)
                    ?: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.branchTarget(ins) ?: return@forEach
                val calleeInfo = mapping.getMethodInfo(calleeAddr) ?: return@forEach
                if (calleeInfo.className.startsWith("com.oracle.svm.")) return@forEach
                val retIp = ins.address + ins.size
                val stack = contexts[retIp]
                val pair = calleeInfo.className to calleeInfo.methodName
                if (stack == null) {
                    directCalleeSet.add(pair)
                } else if (stack.size == 1) {
                    val outer = stack.single()
                    if (outer.className == owner && outer.methodName == name) {
                        directCalleeSet.add(pair)
                        if (outer.bci >= 0) bciCallees.add(outer.bci to pair)
                    }
                }
            }
        }

        fun matchesInvoke(ins: io.vlinx.image.analyzer.codegen.PlatformBytecode.Instruction, cOwner: String, cName: String): Boolean {
            if (ins.opcode == 186) return true
            if (ins.opcode !in 182..185) return false
            val m = ins.member ?: return false
            return m.name == cName && (m.owner == cOwner || hubs.isSubtype(cOwner, m.owner) || hubs.isSubtype(m.owner, cOwner))
        }

        // Tier 1: Exact (BCI, callee) match against bytecode instructions.
        if (bciCallees.isNotEmpty()) {
            val strictBci = paired.filter { (_, bc) ->
                val byOff = bc.instructions.associateBy { it.offset }
                observedBcis.all { it in byOff } &&
                    bciCallees.all { (bci, callee) ->
                        val ins = byOff[bci] ?: return@all false
                        matchesInvoke(ins, callee.first, callee.second)
                    }
            }
            strictBci.singleOrNull()?.first?.let { return it }
            if (strictBci.isEmpty()) {
                val calleeAtBciOnly = paired.filter { (_, bc) ->
                    val byOff = bc.instructions.associateBy { it.offset }
                    bciCallees.all { (bci, callee) ->
                        val ins = byOff[bci] ?: return@all false
                        matchesInvoke(ins, callee.first, callee.second)
                    }
                }
                calleeAtBciOnly.singleOrNull()?.first?.let { return it }
            }
        }

        // Tier 2: Direct callee-set match independent of BCI offsets (tolerates minor patch BCI shifts).
        if (directCalleeSet.isNotEmpty()) {
            fun matchAllCallees(callees: Set<Pair<String, String>>): PlatformMethodLines.Shape? {
                if (callees.isEmpty()) return null
                return paired.filter { (_, bc) ->
                    val invokes = bc.instructions.filter { it.opcode in 182..185 && it.member != null }
                    callees.all { (cOwner, cName) ->
                        invokes.any { ins -> matchesInvoke(ins, cOwner, cName) }
                    }
                }.singleOrNull()?.first
            }
            matchAllCallees(directCalleeSet)?.let { return it }
            val nonImplicitThrow = directCalleeSet.filterNot { (cOwner, cName) ->
                cName == "<init>" && hubs.isSubtype(cOwner, "java.lang.Throwable")
            }.toSet()
            if (nonImplicitThrow.size < directCalleeSet.size) {
                matchAllCallees(nonImplicitThrow)?.let { return it }
            }
        }
        return null
    }

    /**
     * Resolves a compiled JDK dynamic proxy method (`jdk.proxyN.$ProxyM.methodName`) directly from
     * its heap-stored `java.lang.reflect.Method` constant (or, if none is embedded directly, from
     * the unique most-specific subinterface declaration matching entry register reads).
     */
    private fun jdkProxySignature(binary: BinaryFile, target: Long, cls: String, name: String): CoreSignature? {
        val hubs = Hubs.of(binary)
        if (hubs.hub(cls)?.superName != "java.lang.reflect.Proxy") return null
        val encoded = EncodedReflectionSignatures.of(binary)
        // 1. Direct binary proof from the `java.lang.reflect.Method` heap constant referenced by `$ProxyM.name`
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)
        val ssa = flow?.let { runCatching { SsaBuilder(it, abi).build() }.getOrNull() }
        if (ssa != null) {
            val roots = ExpressionRoots()
            val r14 = Expr.Entry(ssa.abi.heapBaseLoc, 8)
            val methodSigs = LinkedHashMap<Pair<List<String>, String>, CoreSignature>()
            fun collectMethodRefs(e: Expr?) {
                if (e == null) return
                SsaBuilder.rewrite(e) { n ->
                    val r = roots.resolve(n)
                    val heapOff: Long? = when (r) {
                        is Expr.Binary -> if (r.op == BinOp.ADD) {
                            val ra = roots.resolve(r.a); val rb = roots.resolve(r.b)
                            when {
                                ra == r14 && rb is Expr.Const -> rb.value
                                rb == r14 && ra is Expr.Const -> ra.value
                                else -> null
                            }
                        } else null
                        is Expr.Load -> if (r.width == 4) {
                            val la = roots.resolve(r.address) as? Expr.Binary
                            val sfOff = if (la != null && la.op == BinOp.ADD) {
                                val a = roots.resolve(la.a); val b = roots.resolve(la.b)
                                when {
                                    a == r14 && b is Expr.Const -> b.value
                                    b == r14 && a is Expr.Const -> a.value
                                    else -> null
                                }
                            } else null
                            sfOff?.let { try { (binary.readIntFromHeap(it).toLong() and 0xFFFF_FFFFL) shl 3 } catch (_: Throwable) { null } }
                        } else null
                        else -> null
                    }
                    if (heapOff != null && heapOff > 0L) {
                        val msig = encoded.heapMethodSignature(heapOff)
                        if (msig != null && msig.name == name && !msig.isStatic) {
                            methodSigs.putIfAbsent(msig.params to msig.returnType, msig)
                        }
                    }
                    null
                }
            }
            for (b in ssa.blocks.values) {
                for (st in b.stmts) when (st) {
                    is Stmt.Assign -> collectMethodRefs(st.value.def)
                    is Stmt.Call -> st.site.env.values.forEach(::collectMethodRefs)
                    is Stmt.Store -> { collectMethodRefs(st.target); collectMethodRefs(st.value) }
                    else -> Unit
                }
            }
            methodSigs.values.singleOrNull()?.let { return it }
        }
        // 2. Fallback: unique most-specific subinterface declaration matching entry register reads
        val seen = LinkedHashSet<String>()
        val q = ArrayDeque<String>()
        hubs.interfacesOf(cls).forEach(q::add)
        while (q.isNotEmpty() && seen.size < 128) {
            val cur = q.removeFirst()
            if (!seen.add(cur)) continue
            hubs.interfacesOf(cur).forEach(q::add)
            RuntimeDependencies.interfaces(binary, cur).forEach(q::add)
        }
        val cands = LinkedHashMap<Triple<String, List<String>, String>, CoreSignature>()
        for (iface in seen) {
            for (sh in shapes(binary, iface, name)) {
                if (sh.isStatic) continue
                val sig = fromDescriptor(iface, name, sh.descriptor, false, sh.isPublic)
                cands.putIfAbsent(Triple(iface, sig.params, sig.returnType), sig)
            }
            for (rm in encoded.declaredMethods(iface)) {
                if (rm.name == name && (rm.modifiers and 0x1048) == 0) {
                    val sig = CoreSignature(iface, name, rm.params, rm.returnType, isStatic = false, isPublic = true)
                    cands.putIfAbsent(Triple(iface, sig.params, sig.returnType), sig)
                }
            }
        }
        if (cands.isEmpty()) return null
        val reads = entryReads(binary, target)
        val filtered = if (reads == null) cands.values.toList() else cands.values.filter { matches(it, reads, abi) }
        val byShape = filtered.distinctBy { it.params to it.returnType }
        byShape.singleOrNull()?.let { return it }
        // Prefer the unique most-specific subinterface override when all candidates share the same arity
        val arities = filtered.map { it.params.size }.distinct()
        if (arities.size == 1) {
            val mostSpecific = filtered.filter { cand ->
                filtered.all { other -> cand.owner == other.owner || hubs.isSubtype(cand.owner, other.owner) }
            }.distinctBy { it.params to it.returnType }
            mostSpecific.singleOrNull()?.let { return it }
        }
        return null
    }

    /** 某个 JDK 类里同名方法的形态(优先取与镜像版本一致的 JDK) */
    internal fun shapes(binary: BinaryFile, owner: String, name: String): List<PlatformMethodLines.Shape> {
        RuntimeDependencies.shapes(binary, owner)?.let { return it.filter { s -> s.name == name } }
        val jdk = PlatformJdk.homeFor(binary)
        return (jdk?.let { PlatformMethodLines.methodsFromJdk(owner, it) } ?: PlatformMethodLines.methods(owner)).filter { it.name == name }
    }

    /** 入口读取：寄存器 → (最大读取宽度, 是否作为指针解引用) */
    data class EntryRead(val width: Int, val pointer: Boolean)
    private val entryReadCache = HashMap<Pair<BinaryFile, Long>, Map<String, EntryRead>?>()

    private fun entryReads(binary: BinaryFile, target: Long): Map<String, EntryRead>? {
        val key = binary to target
        synchronized(entryReadCache) {
            if (entryReadCache.containsKey(key)) return entryReadCache[key]
            return entryReadsUncached(binary, target).also { entryReadCache[key] = it }
        }
    }

    internal fun consumesParameter(binary: BinaryFile, target: Long, location: Loc): Boolean {
        val register = (location as? Loc.Reg)?.name ?: return false
        return register in entryReads(binary, target).orEmpty() ||
            register in ProgramFacts.of(binary).forwardedEntries(target)
    }

    internal fun parameterUseWidths(binary: BinaryFile, target: Long, location: Loc, type: String): Set<Int> {
        val register = (location as? Loc.Reg)?.name ?: return emptySet()
        return parameterUseWidths(register, type, entryReads(binary, target)?.get(register),
            ProgramFacts.of(binary).forwardedEntries(target)[register].orEmpty())
    }

    /** Native consumption establishes argument presence/width even when its
     * Java type is unknown. It does not establish a nominal reference type. */
    internal fun parameterUseWidths(register: String, type: String, physical: EntryRead?,
                                    forwarded: Set<Int>): Set<Int> {
        if (physical == null && forwarded.isEmpty()) return emptySet()
        if (type !in setOf("?", "any", "const", "void", "null", "ref?"))
            return setOf(if (type in setOf("boolean", "byte", "char", "short", "int", "float")) 4 else 8)
        // An opaque vector read cannot select a scalar floating ABI. For GPRs,
        // preserve only the widths actually read, including forwarded uses.
        if (register !in TargetAbi.LINUX_AMD64.intParamSet && register !in TargetAbi.DARWIN_AARCH64.intParamSet) return emptySet()
        return (forwarded + listOfNotNull(physical?.width)).filterTo(linkedSetOf()) { it in setOf(1, 2, 4, 8) }
    }

    private fun entryReadsUncached(binary: BinaryFile, target: Long): Map<String, EntryRead>? {
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return null
        val physical = entryReads(flow, abi)
        // <init> has a known void result independently of register residue.
        // Saving an unused ABI register around allocation is not a Java input.
        if (binary.svmMapping().getMethodInfo(target)?.methodName != "<init>") return physical
        if (flow.instructions.values.any { i ->
                (io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isUnconditionalJump(i) ||
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isConditionalBranch(i)) &&
                io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.branchTarget(i)?.let {
                    it !in flow.instructions && io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.runtimeExit(
                        binary.svmMapping().getMethodName(it)?.substringBefore('(')) == null
                } != false }) return physical
        val ssa = try { SsaBuilder(flow, abi).build() } catch (_: Exception) { return physical }
        val live = EntryValueUses.live(ssa, { site ->
            val name = site.target?.let(binary.svmMapping()::getMethodName)?.substringBefore('(')
            when {
                io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewInstance(name) -> listOf(abi.intArg(0))
                io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(name) -> listOf(abi.intArg(0), abi.intArg(1))
                else -> null // Unknown callees may consume registers or caller stack slots.
            }
        }, emptySet()) ?: return physical
        return physical.filterKeys { Loc.Reg(it) in live }
    }

    private val FIXED_NON_ARG_REGS = setOf("r14", "r15", "rip", "x27", "x28", "x29", "x18", "sp")
    internal fun entryReads(flow: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow, abi: TargetAbi = flow.abi): Map<String, EntryRead> {
        val out = HashMap<String, EntryRead>()
        val frame by lazy { io.vlinx.image.analyzer.ir1.analysis.NativeStackFrame(flow) }
        val abiArgs = abi.allJavaParamRegNames
        if (abi.isAarch64) {
            val readOp0Ops = setOf("str", "strb", "strh", "stur", "sturb", "sturh", "stlr", "stlrb", "stlrh",
                "stp", "stnp", "cmp", "cmn", "tst", "cbz", "cbnz", "tbz", "tbnz", "movk", "bfi", "bfxil",
                "fcmp", "fcmpe", "fccmp", "fccmpe", "cas", "casa", "casl", "casal", "casb", "cash",
                "ldadd", "ldadda", "ldaddl", "ldaddal", "swp", "swpa", "swpl", "swpal")
            val writePairOps = setOf("ldp", "ldnp", "ldpsw", "ldxp", "ldaxp")
            for (insn in flow.instructions.values) {
                if (io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.isCall(insn)) continue
                val args = insn.args
                if (insn.op == "eor" && args.size == 3 && args[1] == args[2]) continue
                for ((i, operand) in args.withIndex()) {
                    val o = operand.trim()
                    val isWriteOnly = (i == 0 && insn.op !in readOp0Ops) || (i == 1 && insn.op in writePairOps)
                    val regs = ArrayList<Triple<String, Int, Boolean>>()
                    Aarch64Semantics.gpr(o)?.let { if (!isWriteOnly) regs.add(Triple(it.first, it.second, false)) }
                    Aarch64Semantics.fp(o)?.let { if (!isWriteOnly) regs.add(Triple(it.first, 16, false)) }
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.memory(o, arm64 = true)?.let { m ->
                        regs.add(Triple(m.base, 8, true))
                        m.index?.let { regs.add(Triple(it, 8, false)) }
                    }
                    for ((reg, width, pointer) in regs) {
                        if (pointer && (reg !in FIXED_NON_ARG_REGS || reg in flow.writtenRegisters)) {
                            val origin = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.register(flow, insn.address, reg, 8, frame)
                            if (origin != null) {
                                val old = out[origin]
                                out[origin] = EntryRead(maxOf(old?.width ?: 0, 8), true)
                            }
                        }
                        if (reg !in abiArgs) continue
                        val loc = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(reg)
                        val reaching = flow.reaching(insn.address, loc)
                        if (Long.MIN_VALUE !in reaching) continue
                        val old = out[reg]
                        out[reg] = EntryRead(maxOf(old?.width ?: width, width), (old?.pointer ?: false) || pointer)
                    }
                }
            }
            return out
        }
        val pureWrites = setOf("mov", "movzx", "movsx", "movsxd", "lea", "movabs", "pop", "movss", "movsd", "movq", "movd", "movaps", "movapd", "cvtsi2sd", "cvtsi2ss")
        for (insn in flow.instructions.values) {
            if (insn.op == "call") continue
            val args = insn.args
            // 操作数全相同的异或是清零：只写不读
            if ((insn.op.contains("xor")) && args.size >= 2 && args.all { it.trim() == args[0].trim() }) continue
            for ((i, operand) in args.withIndex()) {
                val o = operand.trim()
                // AVX 三操作数的转换/开方(vcvtsi2sd dst, src1, src2)：src1 只提供结果的高位，低位来自 src2，不是读取
                if (i == 1 && args.size == 3 && (insn.op.startsWith("vcvt") || insn.op.startsWith("vsqrts"))) continue
                // setcc 只有一个操作数，也是只写
                // AVX 三操作数写法(vmulsd dst, a, b)：目的操作数只写
                val isWriteOnly = i == 0 && args.size == 3 && insn.op.startsWith("v") ||
                    i == 0 && insn.op.startsWith("set") || i == 0 && args.size >= 2 && (insn.op in pureWrites ||
                    insn.op.startsWith("mov") || insn.op.startsWith("vmov") || insn.op.startsWith("cvt") || insn.op.startsWith("vcvt"))
                val regs = ArrayList<Triple<String, Int, Boolean>>()
                X86Semantics.gpr(o)?.let { if (!isWriteOnly) regs.add(Triple(it.first, it.second, false)) }
                X86Semantics.xmm(o)?.let { if (!isWriteOnly && !(insn.op.startsWith("xorp") && args.size == 2 && args[0] == args[1])) regs.add(Triple(it, 16, false)) }
                io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.memory(o)?.let { m ->
                    // lea 只算地址不访存：寄存器按目标宽度作普通读取
                    if (insn.op == "lea") {
                        val w = X86Semantics.gpr(args[0])?.second ?: 8
                        regs.add(Triple(m.base, w, false)); m.index?.let { regs.add(Triple(it, w, false)) }
                    } else { regs.add(Triple(m.base, 8, true)); m.index?.let { regs.add(Triple(it, 8, false)) } }
                }
                for ((reg, width, pointer) in regs) {
                    // A dereference after a full-width spill/reload still consumes
                    // the original entry pointer. This only establishes an address
                    // use, never the object's class. Reject truncations, arithmetic,
                    // clobbered registers and disagreeing reaching definitions.
                    if (pointer && (reg !in FIXED_NON_ARG_REGS || reg in flow.writtenRegisters)) {
                        val origin = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.register(flow, insn.address, reg, 8, frame)
                        if (origin != null) {
                            val old = out[origin]
                            out[origin] = EntryRead(maxOf(old?.width ?: 0, 8), true)
                        }
                    }
                    if (reg !in abiArgs) continue
                    val loc = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(reg)
                    val reaching = flow.reaching(insn.address, loc)
                    if (Long.MIN_VALUE !in reaching) continue
                    val old = out[reg]
                    out[reg] = EntryRead(maxOf(old?.width ?: width, width), (old?.pointer ?: false) || pointer)
                }
            }
        }
        return out
    }

    /** 用户类：main 所在的类，以及镜像里 JDK 类文件没有、也不属于镜像运行时的类 */
    fun isUserClass(binary: BinaryFile, owner: String): Boolean {
        val mainOwner = synchronized(mainOwners) {
            mainOwners[binary] ?: binary.svmMapping().getMethodInfo(binary.getJavaMainAddr())?.className
                ?.also { mainOwners[binary] = it }
        } ?: return false
        return owner == mainOwner || Hubs.of(binary).isUser(owner)
    }

    /**
     * 先使用与原生调用目标绑定的反射签名。没有完整元数据时，事实来源：入口处实际读取的参数寄存器(个数与大类)、返回时 rax/xmm0
     * 怎么写的、参数原样传给 JDK 方法时那个形参的类型，以及跨方法事实(各调用处实参的类型、
     * 返回值的类型，见 ProgramFacts)。
     *
     * 出现在 vtable 里的是实例(虚)方法，rdi 是接收者；同一 vtable 位置上的各个实现互相覆盖，
     * 签名必须一致，所以合在一起推断。不在 vtable 里的方法按静态方法输出：被直接调用的实例方法
     * 就把接收者当作第一个参数，行为相同。
     * 引用参数的类型不知道时记为 "?"：调用方照样按它登记实参类型，本方法本身不输出。
     */
    fun inferUser(binary: BinaryFile, target: Long, owner: String, name: String): CoreSignature? {
        val abi = TargetAbi.of(binary)
        // The JVM initializer descriptor is fixed, independently of register liveness.
        if (name == "<clinit>") return CoreSignature(owner, name, emptyList(), "void", true, false, "()V")
        // 单独编译出来的构造方法：第一个整数参数寄存器是新对象，其余是构造参数，没有返回值
        if (name == "<init>") {
            runtimeSignature(binary, target, owner, name)?.let { return it }
            val raw = rawUser(binary, target, true) ?: return null
            val facts = ProgramFacts.of(binary)
            val references = gcEntryReferences(binary, target)
            val locations = CoreSignature(owner, name, raw.first, "void", false, true).locations(abi).drop(1)
            val params = raw.first.mapIndexed { i, t -> constructorParamType(t, facts.argType(target, i + 1),
                facts.hasNullArgument(target, i + 1), locations[i].first in references) }
            return CoreSignature(owner, "<init>", params, "void", false, true)
        }
        if (name == "main" || name.startsWith("<")) return null
        EncodedReflectionSignatures.of(binary).signature(target, owner, name)?.let { return it }
        // Rebind only with positive external linkage evidence. Missing line
        // metadata must not erase an existing native ABI (including static
        // framework entry points). Such calls retain the normal inference path.
        runtimeSignature(binary, target, owner, name)?.let { return it }
        val hubs = Hubs.of(binary)
        val virtual = target in hubs.virtualMethods
        // 覆盖 JDK 方法(equals、toString、接口方法)：签名就是被覆盖的那个
        if (virtual) jdkOverride(binary, target, owner, name)?.let { return CoreSignature(owner, name, it.params, it.returnType, false, true) }
        val group = if (virtual) overrideGroup(binary, target) else listOf(target)
        val raws = group.map { rawUser(binary, it, virtual) ?: return null }
        val facts = ProgramFacts.of(binary)
        val count = raws.maxOf { it.first.size }
        // The legacy emitter and its callers already share a proved native
        // primitive ABI. Preserve its physical locations, including holes left
        // by optimized-away parameters, when core emits the same static method.
        val native = if (virtual) null else binary.methods[target]?.takeIf { it.explicitNativeParameters }?.let { method ->
            io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)?.let { flow ->
                NativeParameters.locations(flow, method.entryParameterTypes, binary.svmMapping().getTotalFrameSize(target), abi)
            }
        }
        val rawLocations = if (native == null) emptyList() else
            CoreSignature(owner, name, raws.single().first, "void", true, true).locations(abi.defaultStackParamBase, abi).map { it.first }
        val params = native?.mapIndexed { i, (location, type) ->
            val rawIndex = rawLocations.indexOf(location)
            nativeParameterType(type, raws.single().first.getOrNull(rawIndex) == "?u",
                facts.argType(target, i), facts.hasNullArgument(target, i))
        } ?: (0 until count).map { i ->
            val raw = raws.mapNotNull { it.first.getOrNull(i) }
            val observed = group.mapNotNull { facts.argType(it, i + if (virtual) 1 else 0) }.toSet()
            val nullArgument = group.any { facts.hasNullArgument(it, i + if (virtual) 1 else 0) }
            // The scalar ABI width cannot override an uncompressed object-root
            // slot. Require the same proof for every implementation in a group.
            val location = abi.javaIntParams
                .getOrNull(i + if (virtual) 1 else 0)?.let { Loc.Reg(it) }
            val gcReference = location != null && raw.any { it == "long?" || it == "?" } &&
                group.all { location in gcEntryReferences(binary, it) }
            // A sibling implementation may only forward the word, but that
            // cannot erase another implementation's actual address use. This
            // rules out a scalar guess; it supplies no nominal object type.
            val pointerUse = location != null && group.any { entryReads(binary, it)?.get(location.name)?.pointer == true }
            val referenceUse = gcReference || pointerUse
            val maybeRef = "long?" in raw && (referenceUse || observed.isNotEmpty() && observed.none { it in ProgramFacts.PRIMITIVE })
            // 按数组方式读取的指针参数(+4 读长度、+8 起读元素)也可能是字段恰在这些偏移上的对象：调用处实参是对象就按对象
            val observedObject = observed.isNotEmpty() && observed.none { it in ProgramFacts.PRIMITIVE || it.endsWith("[]") }
            // 4 字节元素的数组也可能是引用数组(元素是压缩引用)：调用处实参是引用数组就按它
            val observedRefArray = observed.isNotEmpty() && observed.all { it.endsWith("[]") && it.removeSuffix("[]") !in ProgramFacts.PRIMITIVE }
            val seen = raw.filter { it != "?" && it != "?u" && !(maybeRef && it == "long?") && !(observedObject && it.endsWith("[]")) && !(observedRefArray && it == "int[]") && !observedArrayStorage(it, observed) }
                .map { if (it == "long?") "long" else it }.toSet()
            when {
                referenceUse && (raw.any { it in ProgramFacts.PRIMITIVE } || observed.any { it in ProgramFacts.PRIMITIVE }) -> "?"
                seen.size > 1 -> if (seen == setOf("int", "long")) "long" else return null
                seen.size == 1 -> seen.single()
                raw.all { it == "?u" } && nullArgument && observed.any { it in ProgramFacts.PRIMITIVE } -> "?"
                observed.isEmpty() && raw.all { it == "?u" } -> unusedParameterType(null, nullArgument)
                // GC roots prove reference kind, not a nominal Object class.
                // A validated read-only storage contract is more informative.
                observed.isEmpty() -> (if (!virtual) facts.entryStorageType(target, i) else null)
                    ?: (if (!virtual && i == 0 && pointerUse && "__BeanDefinitions" in owner && name.startsWith("lambda\$") &&
                        isInlinedRegisteredBeanParam0(binary, target)
                    ) "org.springframework.beans.factory.support.RegisteredBean" else null)
                    ?: if (gcReference) "java.lang.Object" else "?"
                else -> ProgramFacts.common(binary, observed) ?: "?"
            }
        }
        val rets = raws.map { it.second }.toMutableSet()
        group.forEach { m -> facts.returnType(m)?.let { rets.remove(null); rets.add(it) } }
        val known = rets.filterNotNull().filter { it != "any" }.toSet()
        val floatingUses = group.flatMap { facts.floatingReturnUses(it) }.toSet()
        val floatingRet = if (floatingUses.isEmpty()) null else {
            val t = floatingUses.singleOrNull() ?: return null
            val width = if (t == "float") 4 else 8
            // The producer's scalar writes must agree with the consumer. This also
            // rules out interpreting a truncated double bit pattern as a float return.
            if (group.any { floatingReturnWidth(binary, it) != width }) return null
            t
        }
        // A void method can leave either an integer or an object in rax. Only
        // an actual consumer (including through forwarding callers) makes that
        // register a required result. Conflicting residues must not discard the
        // parameter signature: callers still need it to record argument and
        // result-use facts. Unknown results remain blocked at Java emission.
        val finalRet = floatingRet ?: provisionalReturnType(known, group.all { facts.resultNeverUsed(it) },
            {
                referenceReturnType(binary, target) ?: run {
                    val rp = facts.returnParameterIndices(target)
                    if (rp.isNotEmpty() && rp.all { pi -> params.getOrNull(pi)?.let { it != "?" && it !in ProgramFacts.PRIMITIVE } == true }) {
                        ProgramFacts.common(binary, rp.map { params[it] })
                    } else null
                }
            }, { ProgramFacts.common(binary, it) })
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-user $owner.$name virtual=$virtual group=${group.size} params=$params ret=$finalRet")
        return CoreSignature(owner, name, params, finalRet, !virtual, true, nativeLocations = native?.map { it.first })
    }

    private fun isInlinedRegisteredBeanParam0(binary: BinaryFile, target: Long): Boolean {
        val rbCls = "org.springframework.beans.factory.support.RegisteredBean"
        if (!RuntimeDependencies.contains(binary, rbCls)) return false
        val bfOff = RuntimeDependencyFields.of(binary).offsetOf(rbCls, "beanFactory") ?: return false
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target, false) ?: return false
        val ssa = try { SsaBuilder(flow, abi).build() } catch (_: Throwable) { return false }
        val mapping = binary.svmMapping()
        val roots = ExpressionRoots()
        val rdiEntry = Expr.Entry(abi.intArg(0), 8)
        val r14Entry = Expr.Entry(abi.heapBaseLoc, 8)
        for (b in ssa.blocks.values) {
            for (st in b.stmts) {
                if (st !is Stmt.Call) continue
                val tn = st.site.target?.let(mapping::getMethodName) ?: continue
                if (tn != "org.springframework.beans.factory.support.AbstractBeanFactory.doGetBean") continue
                val recv = roots.resolve(st.site.env[abi.intArg(0)] ?: continue) as? Expr.Binary ?: continue
                if (recv.op != BinOp.ADD) continue
                val scaled = when {
                    roots.resolve(recv.a) == r14Entry -> roots.resolve(recv.b)
                    roots.resolve(recv.b) == r14Entry -> roots.resolve(recv.a)
                    else -> continue
                } as? Expr.Binary ?: continue
                if (scaled.op != BinOp.MUL || (roots.resolve(scaled.b) as? Expr.Const)?.value != 8L) continue
                var idx = roots.resolve(scaled.a)
                var n = 0
                while ((idx is Expr.Ext || idx is Expr.Trunc) && n++ < 8) {
                    idx = roots.resolve(if (idx is Expr.Ext) idx.a else (idx as Expr.Trunc).a)
                }
                val ld = idx as? Expr.Load ?: continue
                if (ld.width != 4) continue
                val la = roots.resolve(ld.address) as? Expr.Binary ?: continue
                if (la.op != BinOp.ADD) continue
                val l = roots.resolve(la.a); val r = roots.resolve(la.b)
                val matches = (l == rdiEntry && (r as? Expr.Const)?.value == bfOff) ||
                    (r == rdiEntry && (l as? Expr.Const)?.value == bfOff)
                if (matches) return true
            }
        }
        return false
    }

    internal fun provisionalReturnType(known: Set<String>, discarded: Boolean,
                                       reference: () -> String?, common: (Set<String>) -> String?): String = when {
        discarded -> "void"
        known.isEmpty() -> reference() ?: "?"
        known.size == 1 -> known.single()
        else -> common(known) ?: "?"
    }


    private data class OverrideCand(
        val declOwner: String,
        val descriptor: String,
        val isAbstract: Boolean,
        val fromSuperclass: Boolean,
        val sig: CoreSignature
    )

    /**
     * target 覆盖的 JDK/依赖方法签名：父类链上 JDK/依赖类的 hub 在同一 vtable 偏移处是同名方法；
     * 或者非私有/非 final 的父类方法、实现的接口方法经 ABI 入口寄存器筛选与抽象优先级唯一确定。
     */
    private fun jdkOverride(binary: BinaryFile, target: Long, owner: String, name: String): CoreSignature? {
        val hubs = Hubs.of(binary)
        val mapping = binary.svmMapping()
        val offsets = hubs.allHubs().flatMap { h -> hubs.vtable(h).filterValues { it == target }.keys }.toSet()
        val superChain = hubs.superChain(owner).drop(1)
        for (sup in superChain) {
            if (isUserClass(binary, sup) && !RuntimeDependencies.contains(binary, sup)) continue
            val h = hubs.hub(sup) ?: continue
            for (off in offsets) {
                val m = hubs.vtableEntry(h, off) ?: continue
                val info = mapping.getMethodInfo(m) ?: continue
                if (info.methodName == name && (!isUserClass(binary, info.className) || RuntimeDependencies.contains(binary, info.className))) return at(binary, m)
            }
        }

        val jdk = PlatformJdk.homeFor(binary)
        fun bytecodeMethods(cls: String): List<io.vlinx.image.analyzer.codegen.PlatformBytecode.Method> =
            RuntimeDependencies.methods(binary, cls)
                ?: jdk?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk(cls, it) }
                ?: io.vlinx.image.analyzer.codegen.PlatformBytecode.methods(cls)

        val cands = ArrayList<OverrideCand>()
        val concreteSuperDescs = HashSet<String>()
        val ownerPkg = owner.substringBeforeLast('.', "")

        // 1. Collect non-static overridable (!private && !final) methods on JDK / RuntimeDependencies superclasses.
        for (sup in superChain) {
            if (sup == "java.lang.Object") continue
            if (isUserClass(binary, sup) && !RuntimeDependencies.contains(binary, sup)) continue
            val methods = bytecodeMethods(sup).filter { it.name == name }
            val nonBridge = methods.filter { (it.access and 0x1040) == 0 }.ifEmpty { methods }
            for (m in nonBridge) {
                if ((m.access and (0x0002 or 0x0008 or 0x0010)) != 0) continue // private, static, final
                val isPublicOrProtected = (m.access and (0x0001 or 0x0004)) != 0
                if (!isPublicOrProtected && sup.substringBeforeLast('.', "") != ownerPkg) continue
                val isAbstract = (m.access and 0x0400) != 0
                if (!isAbstract) concreteSuperDescs.add(m.descriptor)
                val sig = fromDescriptor(sup, name, m.descriptor, false, true)
                cands.add(OverrideCand(sup, m.descriptor, isAbstract, true, sig))
            }
        }

        // 2. Collect non-static methods on JDK / RuntimeDependencies interfaces (including transitive superinterfaces).
        val ifaceSet = LinkedHashSet<String>()
        val ifaceQueue = ArrayDeque<String>()
        for (h in hubs.allHubs()) {
            if (hubs.isInterface(h.name) == true &&
                (!isUserClass(binary, h.name) || RuntimeDependencies.contains(binary, h.name)) &&
                hubs.isSubtype(owner, h.name)
            ) {
                if (ifaceSet.add(h.name)) ifaceQueue.add(h.name)
            }
        }
        val directParents = HashMap<String, Set<String>>()
        while (ifaceQueue.isNotEmpty() && ifaceSet.size < 256) {
            val cur = ifaceQueue.removeFirst()
            val parents = LinkedHashSet<String>()
            hubs.interfacesOf(cur).forEach(parents::add)
            RuntimeDependencies.interfaces(binary, cur).forEach(parents::add)
            jdk?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.classInfoFromJdk(cur, it)?.interfaces }?.forEach(parents::add)
            directParents[cur] = parents
            for (p in parents) {
                if ((!isUserClass(binary, p) || RuntimeDependencies.contains(binary, p)) && ifaceSet.add(p)) {
                    ifaceQueue.add(p)
                }
            }
        }
        fun isTypeSubtype(sub: String, sup: String): Boolean {
            if (sub == sup || hubs.isSubtype(sub, sup)) return true
            val visited = HashSet<String>()
            val q = ArrayDeque<String>()
            q.add(sub)
            while (q.isNotEmpty()) {
                val c = q.removeFirst()
                if (!visited.add(c)) continue
                val ps = directParents[c] ?: continue
                if (sup in ps) return true
                ps.forEach(q::add)
            }
            return false
        }

        for (iface in ifaceSet) {
            val methods = bytecodeMethods(iface).filter { it.name == name }
            val nonBridge = methods.filter { (it.access and 0x1040) == 0 }.ifEmpty { methods }
            if (nonBridge.isNotEmpty()) {
                for (m in nonBridge) {
                    if ((m.access and (0x0002 or 0x0008)) != 0) continue // private or static
                    val sig = fromDescriptor(iface, name, m.descriptor, false, true)
                    cands.add(OverrideCand(iface, m.descriptor, (m.access and 0x0400) != 0, false, sig))
                }
            } else {
                for (sh in shapes(binary, iface, name)) {
                    if (sh.isStatic) continue
                    val sig = fromDescriptor(iface, name, sh.descriptor, false, true)
                    cands.add(OverrideCand(iface, sh.descriptor, sh.isAbstract, false, sig))
                }
            }
        }

        if (cands.isEmpty()) return null
        val abi = TargetAbi.of(binary)
        val reads = entryReads(binary, target)
        val abiMatched = if (reads == null) cands else cands.filter { matches(it.sig, reads, abi) }
        if (abiMatched.isEmpty()) return null
        abiMatched.distinctBy { it.descriptor }.singleOrNull()?.let { return it.sig }

        // Multiple descriptors survive ABI filtering (e.g. `InstanceSupplier.get(RegisteredBean)` abstract
        // vs `ThrowingSupplier.get(BiFunction)` / `ThrowingSupplier.get()` default methods).
        // When `owner` is a concrete class whose sole virtual method named `name` is `target`, JVM rules
        // guarantee it implements the unimplemented `ACC_ABSTRACT` method (preferring most-specific interface/superclass).
        val isConcreteOwner = hubs.isAbstract(owner) != true && hubs.isInterface(owner) != true
        if (isConcreteOwner) {
            val ownerHub = hubs.hub(owner)
            val ownerVirtualsNamed = if (ownerHub != null) {
                hubs.vtable(ownerHub).values.distinct().filter { m ->
                    mapping.getMethodInfo(m)?.let { it.className == owner && it.methodName == name } == true
                }
            } else emptyList()
            val soleVirtualOverride = ownerVirtualsNamed.singleOrNull() == target ||
                (ownerVirtualsNamed.isEmpty() && mapping.methodsOfClass(owner).filter { it.methodName == name }.singleOrNull()?.address == target)
            if (soleVirtualOverride) {
                val unimplementedAbstracts = abiMatched.filter { it.isAbstract && it.descriptor !in concreteSuperDescs }
                unimplementedAbstracts.distinctBy { it.descriptor }.singleOrNull()?.let { return it.sig }
                if (unimplementedAbstracts.size > 1) {
                    val mostSpecific = unimplementedAbstracts.filter { c ->
                        unimplementedAbstracts.all { o -> isTypeSubtype(c.declOwner, o.declOwner) }
                    }
                    mostSpecific.distinctBy { it.descriptor }.singleOrNull()?.let { return it.sig }
                }
            }
        }
        return null
    }

    private val overrideGroupCache = java.util.WeakHashMap<BinaryFile, HashMap<Long, List<Long>>>()

    /** 与 target 占同一 vtable 位置的全部实现(相关 hub 上同一偏移处的用户方法) */
    fun overrideGroup(binary: BinaryFile, target: Long): List<Long> {
        val cache = synchronized(overrideGroupCache) { overrideGroupCache.getOrPut(binary) { HashMap() } }
        synchronized(cache) { cache[target]?.let { return it } }
        val hubs = Hubs.of(binary)
        val holders = hubs.vtableHolders(target)
        val out = LinkedHashSet<Long>(listOf(target))
        val mapping = binary.svmMapping()
        for ((h, off) in holders) {
            for ((other, m) in hubs.vtableAtOffset(off)) {
                val info = mapping.getMethodInfo(m) ?: continue
                if (!isUserClass(binary, info.className)) continue
                if (!hubs.isSubtype(other.name, h.name) && !hubs.isSubtype(h.name, other.name) && !sharesInterface(hubs, h.name, other.name)) continue
                out.add(m)
            }
        }
        return out.toList().also { synchronized(cache) { cache[target] = it } }
    }

    private fun sharesInterface(hubs: Hubs, a: String, b: String): Boolean =
        hubs.interfacesOf(a).any { it in hubs.interfacesOf(b) }

    /** 单个方法按自身事实推断：(参数类型，不含接收者；不知道的引用为 "?") 与返回类型(不知道为 null) */
    private fun rawUser(binary: BinaryFile, target: Long, receiver: Boolean): Pair<List<String>, String?>? {
        // An indirect call can reveal an entry argument that has no explicit
        // instruction read. Cache against its immutable ABI-use snapshot too.
        val forwarded = ProgramFacts.of(binary).forwardedEntries(target)
        val key = RawUserKey(binary, target, receiver, forwarded)
        synchronized(rawUsers) {
            if (rawUsers.containsKey(key)) return rawUsers[key]
            return rawUserUncached(binary, target, receiver, forwarded).also { rawUsers[key] = it }
        }
    }

    private fun rawUserUncached(binary: BinaryFile, target: Long, receiver: Boolean,
                                forwarded: Map<String, Set<Int>>): Pair<List<String>, String?>? {
        val abi = TargetAbi.of(binary)
        val reads = entryReads(binary, target)?.toMutableMap() ?: return null
        for ((reg, widths) in forwarded) {
            val old = reads[reg]
            reads[reg] = EntryRead(maxOf(old?.width ?: 0, widths.maxOrNull() ?: continue), old?.pointer ?: false)
        }
        val general = abi.javaIntParams
        val floats = abi.javaFpParams
        val used = usageTypes(binary, target) { register ->
            val old = reads[register]
            reads[register] = EntryRead(maxOf(old?.width ?: 0, 8), old?.pointer ?: false)
        }.toMutableMap()
        val frame = binary.svmMapping().getTotalFrameSize(target)
        val stackTypes = if (frame != null) {
            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return null
            StackArguments.types(flow, frame) ?: return null
        } else {
            if (general.last() in reads || floats.last() in reads) return null
            emptyList()
        }
        for ((reg, widths) in forwarded) if (abi.isFpReg(reg)) {
            val type = when (widths.singleOrNull()) { 4 -> "float"; 8 -> "double"; else -> return null }
            if (used[reg] != null && used[reg] != type) return null
            used[reg] = type
        }
        val params = ArrayList<String>()
        val first = if (receiver) 1 else 0
        // 整数/引用参数在前、浮点参数在后：两类寄存器各自按序分配，这样排列的声明与调用处一致
        val lastGeneral = if (stackTypes.any { it !in setOf("float", "double") }) general.lastIndex else general.indexOfLast { it in reads }
        for (i in first..lastGeneral) {
            val reg = general[i]; val r = reads[reg]
            // 窄整数参数在寄存器里已扩展成 int；声明成 int，与旧流水线生成的调用处保持兼容
            params.add(used[reg]?.let { if (it in setOf("char", "byte", "short", "boolean")) "int" else it } ?: when {
                // 没读的形参(后面的形参读了，它才占着位置)：类型由调用处定，没有就按 int
                r == null -> "?u"
                r.pointer -> arrayParamType(binary, target, reg) ?: "?"
                r.width <= 4 -> "int"
                // 8 字节、不解引用：long，或原样转交出去的引用；由调用处的实参类型区分
                else -> "long?"
            })
        }
        val lastFloat = if (stackTypes.any { it in setOf("float", "double") }) floats.lastIndex else floats.indexOfLast { it in reads }
        for (i in 0..lastFloat) {
            val t = used[floats[i]]?.takeIf { it == "float" || it == "double" } ?: return null.also { if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-raw 0x${target.toString(16)} float param ${floats[i]} unknown, reads=$reads") }
            params.add(t)
        }
        params.addAll(stackTypes)
        return (params to returnType(binary, target)).also { if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-raw 0x${target.toString(16)} $it") }
    }

    /**
     * 参数的用法：入口处的参数寄存器原样(可经扩展/截断)作为实参传给一个签名已知的 JDK 方法，
     * 就取那个形参的类型。同一寄存器得到不同类型时不采用。
     */
    private fun usageTypes(binary: BinaryFile, target: Long, consumedReference: ((String) -> Unit)? = null): Map<String, String> {
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return emptyMap()
        val ssa = try { SsaBuilder(flow, abi).build() } catch (t: Throwable) { return emptyMap() }
        val mapping = binary.svmMapping()
        val found = HashMap<String, MutableSet<String>>()
        for (b in ssa.blocks.values) for (st in b.stmts) {
            if (st !is Stmt.Call) continue
            val callee = st.site.target ?: continue
            val info = mapping.getMethodInfo(callee) ?: continue
            if (isUserClass(binary, info.className) || info.className.startsWith("com.oracle.svm")) continue
            val abi = flow.abi
            val sig = at(binary, callee)
            if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-usage 0x${st.address.toString(16)} ${info.qualifiedName} sig=${sig?.params} ${sig?.locations(abi.defaultStackParamBase, abi)?.map { (l, _) -> "$l=${st.site.env[l]}" }}")
            if (sig == null) continue
            for ((loc, type) in sig.locations(abi.defaultStackParamBase, abi)) {
                val entry = entryOf(st.site.env[loc] ?: continue, HashSet()) ?: continue
                val reg = (entry.loc as? Loc.Reg)?.name ?: continue
                found.getOrPut(reg) { HashSet() }.add(type)
                if (consumedReference != null && loc is Loc.Reg) {
                    // A declaration alone may include native-unused parameters.
                    // Corroborate consumption in the callee and a full-width
                    // copy of the caller entry before extending the caller ABI.
                    forwardedReferenceEntry(flow, st.address, loc.name, type,
                        entryReads(binary, callee)?.get(loc.name))?.let(consumedReference)
                }
            }
        }
        val byUse = found.mapNotNull { (k, v) -> v.singleOrNull()?.let { k to it } }.toMap()
        // 浮点参数寄存器的读取宽度：movss/cvtss 读 4 字节是 float，movsd/cvtsd 读 8 字节是 double
        val widths = HashMap<String, MutableSet<Int>>()
        fun scan(e: Expr) = SsaBuilder.rewrite(e) { n ->
            val w = when (n) {
                is Expr.Trunc -> (n.a as? Expr.Entry)?.let { n.width }
                is Expr.Float -> null
                else -> null
            }
            if (w != null) ((n as Expr.Trunc).a as Expr.Entry).loc.let { l -> if (l is Loc.Reg && TargetAbi.isFpRegName(l.name)) widths.getOrPut(l.name) { HashSet() }.add(w) }
            if (n is Expr.Float) for (arg in n.args) if (arg is Expr.Entry && (arg.loc as? Loc.Reg)?.name?.let(TargetAbi::isFpRegName) == true) widths.getOrPut((arg.loc as Loc.Reg).name) { HashSet() }.add(n.width)
            null
        }
        for (b in ssa.blocks.values) for (st in b.stmts) when (st) {
            is Stmt.Assign -> st.value.def?.let(::scan)
            is Stmt.Store -> { scan(st.value) }
            else -> {}
        }
        val byWidth = widths.mapNotNull { (k, v) -> when (v.singleOrNull()) { 4 -> k to "float"; 8 -> k to "double"; else -> null } }.toMap()
        return byWidth + byUse
    }

    internal fun forwardedReferenceEntry(flow: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow,
                                        address: Long, register: String, type: String, consumed: EntryRead?): String? {
        if (consumed?.width != 8 || type in ProgramFacts.PRIMITIVE ||
            type in setOf("?", "?u", "ref?", "any", "const", "null", "void")) return null
        return io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.register(flow, address, register, 8)
    }

    /** 沿复制、扩展、截断与平凡 phi(输入除回到自身的循环外都是同一个入口值)回溯到入口值 */
    private fun entryOf(e: Expr, stack: MutableSet<SsaValue>): Expr.Entry? = (trace(e, stack) as? Traced.At)?.entry

    private sealed interface Traced {
        data class At(val entry: Expr.Entry) : Traced
        data object Cycle : Traced
        data object Other : Traced
    }

    private fun trace(e0: Expr, stack: MutableSet<SsaValue>): Traced {
        var e = e0
        while (true) e = when {
            e is Expr.Ext -> e.a
            e is Expr.Trunc -> e.a
            e is Expr.Use && e.value in stack -> return Traced.Cycle
            e is Expr.Use && e.value.def != null -> e.value.def!!
            e is Expr.Use && e.value.isPhi -> {
                stack.add(e.value)
                val ins = e.value.phiInputs!!.values.map { trace(it, stack) }.filter { it != Traced.Cycle }.distinct()
                stack.remove(e.value)
                return ins.singleOrNull() ?: Traced.Other
            }
            e is Expr.Entry -> return Traced.At(e)
            else -> return Traced.Other
        }
    }

    private fun returnType(binary: BinaryFile, target: Long): String? {
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return null
        val ssa = SsaBuilder(flow, abi).build()
        val kinds = HashSet<String>()
        for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Return) {
            val rax = st.env[abi.intRetLoc]
            val xmm = st.env[abi.fpRetLoc]
            // 方法自己写过 xmm0/v0(浮点运算、装载)才可能是浮点返回；调用留下的不算。
            // rax/x0 也在本方法里算过时，看这两个最终值在方法里是否还被别的计算用过：被用过的只是中间结果
            // (比如 w * h 算在 eax、再转成 double 放进 xmm0)，没被用过的才是返回值；分不出来就交给跨方法事实
            val xmmDef = (xmm as? Expr.Use)?.value?.def
            val fpWriteWidth = when (xmmDef) {
                is Expr.Float -> xmmDef.width
                is Expr.Insert -> xmmDef.b.width
                is Expr.Load -> xmmDef.width
                is Expr.Ext -> if (!xmmDef.signed && xmmDef.width == 16 && xmmDef.a.width in setOf(4, 8)) xmmDef.a.width else 0
                else -> 0
            }
            if (xmm is Expr.Use && fpWriteWidth in setOf(4, 8)) {
                val ft = when (fpWriteWidth) { 8 -> "double"; 4 -> "float"; else -> return null }
                val raxWritten = rax is Expr.Use && rax.value.def.let { it != null && it !is Expr.CallResult && it !is Expr.Unknown && it !is Expr.Entry }
                fun usedElsewhere(v: SsaValue): Boolean {
                    var hit = false
                    fun scan(e: Expr?) { if (e != null && !hit) SsaBuilder.rewrite(e) { n -> if (n is Expr.Use && n.value === v) hit = true; null } }
                    for (bb in ssa.blocks.values) {
                        for (p in bb.phis) p.phiInputs!!.values.forEach(::scan)
                        for (x in bb.stmts) when (x) {
                            is Stmt.Assign -> if (x.value.def !is Expr.Use) scan(x.value.def)
                            is Stmt.Store -> { scan(x.target); scan(x.value) }
                            is Stmt.Branch -> scan(x.cond)
                            is Stmt.Call -> { x.site.env.values.forEach(::scan) }
                            else -> {}
                        }
                    }
                    return hit
                }
                fun origin(v: SsaValue): SsaValue { var x = v; var n = 0; while (n++ < 16) { val d = x.def as? Expr.Use ?: break; x = d.value }; return x }
                val xmmUsed = usedElsewhere(origin(xmm.value))
                val raxUsed = raxWritten && usedElsewhere(origin((rax as Expr.Use).value))
                if (xmmUsed) return null
                if (raxWritten && !raxUsed) return null
                kinds.add(ft); continue
            }
            val k = classifyReturnValue(rax ?: return null) { refReturn(binary, it, HashSet()) }.let { k0 ->
                // rax 里是 void 方法调用留下的残值：本方法不返回值
                if (k0 == "any" && voidCallResidue(binary, rax)) "void" else k0
            }
            if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-ret ${rax} -> $k")
            kinds.add(k ?: return null)
        }
        val result = kinds.singleOrNull() ?: kinds.filter { it != "any" }.singleOrNull()
        return if (result == "any") constantReturnType(binary, target) ?: result else result
    }

    /**
     * 返回的是引用：来自 JDK 方法调用结果(取它的返回类型)，或来自分配桩(取类型指针编码的类型)。
     * 经过 phi 时，TLAB 快路径上的指针(读自线程内存)不参与判断。
     */
    private fun refReturn(binary: BinaryFile, e: Expr, seen: MutableSet<SsaValue>): String? {
        var x = e
        while (x is Expr.Use && x.value.def != null && seen.add(x.value)) x = x.value.def!!
        if (x is Expr.Use && x.value.isPhi) {
            if (!seen.add(x.value)) return null
            val kinds = x.value.phiInputs!!.values
                .filter { !(it is Expr.Use && it.value === x.value) && !isTlabOnly(it, HashSet()) }
                .map { refReturn(binary, it, HashSet(seen)) }
            return kinds.distinct().singleOrNull()
        }
        if (x is Expr.Select) {
            val yes = refReturn(binary, x.yes, HashSet(seen)) ?: return null
            val no = refReturn(binary, x.no, HashSet(seen)) ?: return null
            return ProgramFacts.common(binary, listOf(yes, no))
        }
        // r14 + C：镜像堆里的常量对象，类型就是它的类
        if (x is Expr.Binary && x.op == BinOp.ADD) heapOffsetOf(x)?.let { off ->
            val obj = binary.getInstanceFromHeap(off)?.value
            if (obj is io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo) return "java.lang.String"
            Enums.of(binary).constantAt(off)?.let { return it.first }
        }
        val call = (x as? Expr.CallResult)?.call ?: return null
        val target = call.target ?: return null
        val name = binary.svmMapping().getMethodName(target) ?: return null
        if (io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(name)) {
            val hub = constantOf(call.env[TargetAbi.of(binary).intArg(0)] ?: return null) ?: return null
            val info = binary.getInstanceFromHeap(((hub and 0xffffffffL) ushr 5) shl 3)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo ?: return null
            return ClassNameUtils.descriptorToType(info.name).takeIf {
                io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowNewArray(name) == it.endsWith("[]")
            }
        }
        val info = binary.svmMapping().getMethodInfo(target) ?: return null
        if (isUserClass(binary, info.className)) return null
        val sig = at(binary, target) ?: return null
        return sig.returnType.takeIf { it != "void" && it !in setOf("int", "long", "short", "byte", "char", "boolean", "float", "double") }
    }

    /** A known reference arm rules out a scalar guess, but does not give an
     * unknown arm the same nominal type. In particular, an image String plus
     * an opaque call result is not long just because the String uses r14 + C. */
    internal fun classifyReturnValue(e: Expr, referenceType: (Expr) -> String?): String? {
        referenceType(e)?.let { return it }
        if (heapPointer(e, HashSet()) { referenceType(it) != null }) return null
        return classify(e, HashSet())
    }

    /** Decoded heap pointers or independently known references, through copies,
     * phi inputs and selects. This rejects scalar inference, not unknown types. */
    private fun heapPointer(e: Expr, seen: MutableSet<SsaValue>, knownReference: (Expr) -> Boolean): Boolean {
        var x = e
        while (x is Expr.Use && x.value.def != null && seen.add(x.value)) x = x.value.def!!
        if (knownReference(x)) return true
        if (x is Expr.Use && x.value.isPhi) { if (!seen.add(x.value)) return false; return x.value.phiInputs!!.values.any { heapPointer(it, seen, knownReference) } }
        // 保持空值的转换 p != r14 ? p : 0
        if (x is Expr.Select) return heapPointer(x.yes, seen, knownReference) || heapPointer(x.no, seen, knownReference)
        if (x !is Expr.Binary || x.op != BinOp.ADD) return false
        fun r14(y: Expr) = TargetAbi.isHeapBaseEntry(y)
        fun scaled(y0: Expr): Boolean { val y = ExpressionRoots().resolve(y0); return y is Expr.Binary && y.op == BinOp.MUL && (y.b as? Expr.Const)?.value == 8L }
        return r14(x.a) && scaled(x.b) || r14(x.b) && scaled(x.a)
    }

    private fun isTlabOnly(e: Expr, seen: MutableSet<SsaValue>): Boolean {
        if (readsThread(e, HashSet())) return true
        var x = e
        while (x is Expr.Use && x.value.def != null && seen.add(x.value)) x = x.value.def!!
        if (x is Expr.Use && x.value.isPhi && seen.add(x.value)) {
            val ins = x.value.phiInputs?.values.orEmpty()
            var hasTlab = false
            for (inp in ins) {
                if (inp is Expr.Use && inp.value === x.value) continue
                if (isTlabOnly(inp, HashSet(seen))) { hasTlab = true; continue }
                val c = constantOf(inp)
                val h = heapOffsetOf(inp)
                if (c == 0L || h == 0L) continue
                return false
            }
            return hasTlab
        }
        return false
    }

    private fun readsThread(e: Expr, seen: MutableSet<SsaValue>): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n ->
            if (TargetAbi.isThreadEntry(n)) found = true
            if (n is Expr.Use && seen.add(n.value)) n.value.def?.let { if (readsThread(it, seen)) found = true }
            null
        }
        return found
    }

    /** k·r14 + c 中 k = 0 的常量 */
    private fun constantOf(e: Expr): Long? = linear(e)?.takeIf { it.first == 0L }?.second

    /** r14 + c：镜像堆内的地址 c */
    private fun heapOffsetOf(e: Expr): Long? = linear(e)?.takeIf { it.first == 1L }?.second

    private fun linear(e: Expr): Pair<Long, Long>? {
        fun lin(x: Expr, d: Int, seen: MutableSet<SsaValue>): Pair<Long, Long>? = if (d > 32) null else when (x) {
            is Expr.Const -> 0L to x.value
            is Expr.Entry -> if (TargetAbi.isHeapBase(x.loc)) 1L to 0L else null
            is Expr.Use -> when {
                x.value.def != null -> if (seen.add(x.value)) {
                    try { lin(x.value.def!!, d + 1, seen) } finally { seen.remove(x.value) }
                } else null
                x.value.isPhi -> if (seen.add(x.value)) {
                    try {
                        val ins = x.value.phiInputs!!.values.filter { !(it is Expr.Use && it.value === x.value) }
                        val vals = ins.map { lin(it, d + 1, seen) }
                        if (vals.isNotEmpty() && vals.none { it == null }) vals.distinct().singleOrNull() else null
                    } finally { seen.remove(x.value) }
                } else null
                else -> null
            }
            is Expr.Binary -> {
                if (x.op == BinOp.XOR && x.a == x.b) 0L to 0L
                else {
                    val a = lin(x.a, d + 1, seen); val b = lin(x.b, d + 1, seen)
                    if (a == null || b == null) null else when (x.op) {
                        BinOp.ADD -> (a.first + b.first) to (a.second + b.second)
                        BinOp.SUB -> (a.first - b.first) to (a.second - b.second)
                        BinOp.SHL -> if (b.first == 0L) (a.first shl b.second.toInt()) to (a.second shl b.second.toInt()) else null
                        BinOp.XOR -> if (a.first == 0L && b.first == 0L) 0L to (a.second xor b.second) else null
                        else -> null
                    }
                }
            }
            is Expr.Insert -> {
                val a = lin(x.a, d + 1, seen); val b = lin(x.b, d + 1, seen)
                if (a == (0L to 0L) && b == (0L to 0L)) 0L to 0L else null
            }
            is Expr.Ext -> lin(x.a, d + 1, seen)
            is Expr.Trunc -> lin(x.a, d + 1, seen)
            else -> null
        }
        return lin(e, 0, HashSet())
    }

    /**
     * 按数组方式访问的指针参数：读 +4 处的长度、按固定宽度读 +8 起的元素。元素类型取读取宽度与扩展方式：
     * 1 字节 byte，2 字节零扩展 char、符号扩展 short，4 字节 int(读出值参与浮点运算则 float)，
     * 8 字节 long(或 double)。元素是压缩引用的不在此列。
     */
    private fun arrayParamType(binary: BinaryFile, target: Long, reg: String): String? {
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return null
        val ssa = try { SsaBuilder(flow, TargetAbi.of(binary)).build() } catch (t: Throwable) { return null }
        fun fromParam(e: Expr, seen: MutableSet<SsaValue> = HashSet()): Boolean = when (e) {
            is Expr.Entry -> e.loc == Loc.Reg(reg)
            is Expr.Use -> seen.add(e.value) && (e.value.def?.let { fromParam(it, seen) }
                ?: e.value.phiInputs!!.values.filter { !(it is Expr.Use && it.value === e.value) }.let { ins -> ins.isNotEmpty() && ins.all { fromParam(it, HashSet(seen)) } })
            else -> false
        }
        val kinds = HashSet<String>()
        val floatLoads = FloatingLoads.collect(ssa.blocks.values.asSequence().flatMap { it.stmts.asSequence() }
            .filterIsInstance<Stmt.Assign>().mapNotNull { it.value.def })
        // 读出值按压缩引用解码(r14 + 值*8)：那 4 字节是引用(引用数组元素或对象的引用字段)，不是 int
        val decoded = HashSet<Any>()
        fun markCompressed(x0: Expr) {
            var x = x0
            while (true) x = when (x) {
                is Expr.Use -> { if (!decoded.add(x.value)) return; x.value.def ?: return }
                is Expr.Ext -> if (!x.signed) x.a else return
                is Expr.Trunc -> if (x.width >= 4) x.a else return
                is Expr.Load -> { decoded.add(x); return }
                else -> return
            }
        }
        fun scanDecodes(e: Expr?) {
            if (e != null) SsaBuilder.rewrite(e) { n ->
                if (n is Expr.Binary && n.op == BinOp.ADD) {
                    // A decoded reference can be used directly as a field
                    // address: r14 + compressed*8 + displacement. Requiring
                    // r14 to be an immediate ADD operand misses that evidence
                    // and can turn a linked object's fields into int[] data.
                    var reference: Expr? = null
                    if (CompressedAddresses.offset(n) { reference = it; true } != null)
                        reference?.let(::markCompressed)
                }
                null
            }
        }
        for (b in ssa.blocks.values) {
            for (p in b.phis) p.phiInputs?.values?.forEach(::scanDecodes)
            for (st in b.stmts) when (st) {
                is Stmt.Assign -> scanDecodes(st.value.def)
                is Stmt.Store -> { scanDecodes(st.target); scanDecodes(st.value) }
                is Stmt.Branch -> scanDecodes(st.cond)
                is Stmt.Call -> { st.site.env.values.forEach(::scanDecodes); scanDecodes(st.site.indirect) }
                is Stmt.Return -> st.env.values.forEach(::scanDecodes)
                else -> {}
            }
        }
        fun loadedValueDecoded(d: Expr, n: Expr.Load, v: SsaValue): Boolean {
            if (n in decoded) return true
            fun strip(x: Expr): Expr = when {
                x is Expr.Ext && !x.signed -> strip(x.a)
                x is Expr.Trunc && x.width >= 4 -> strip(x.a)
                else -> x
            }
            return strip(d) == n && v in decoded
        }
        for (b in ssa.blocks.values) for (st in b.stmts) if (st is Stmt.Assign) {
            val d = st.value.def ?: continue
            SsaBuilder.rewrite(d) { n ->
                if (n is Expr.Load) {
                    val terms = ArrayList<Expr>()
                    fun flat(x: Expr) { if (x is Expr.Binary && x.op == BinOp.ADD) { flat(x.a); flat(x.b) } else if (x is Expr.Use && (x.value.def as? Expr.Binary)?.op == BinOp.ADD) flat(x.value.def!!) else terms.add(x) }
                    flat(n.address)
                    val base = terms.firstOrNull { fromParam(it) }
                    // Swapping object parameters merges their pointer origins.
                    // A reference load through either origin still contradicts
                    // a primitive-array guess, even though it cannot establish
                    // a positive array shape for either parameter individually.
                    if (n.width == 4 && loadedValueDecoded(d, n, st.value) &&
                        terms.any { ArgumentFlow.mayForward(it, Loc.Reg(reg)) }) {
                        kinds.add("?")
                    } else if (base != null) {
                        val off = terms.filterIsInstance<Expr.Const>().sumOf { it.value }
                        val scaled = terms.firstOrNull { it is Expr.Binary && it.op == BinOp.MUL } as? Expr.Binary
                        val scale = (scaled?.b as? Expr.Const)?.value
                        when {
                            n.width == 4 && loadedValueDecoded(d, n, st.value) -> kinds.add("?")
                            off == 4L && n.width == 4 && scaled == null && terms.size == 2 -> {}   // 长度
                            off >= 8L && (scale == null || scale == n.width.toLong()) -> {
                                val signed = d is Expr.Ext && d.signed && d.a == n
                                val floaty = n in floatLoads
                                kinds.add(when (n.width) {
                                    1 -> "byte[]"; 2 -> if (signed) "short[]" else "char[]"
                                    4 -> if (floaty) "float[]" else "int[]"; 8 -> if (floaty) "double[]" else "long[]"
                                    else -> "?" })
                            }
                            else -> kinds.add("?")
                        }
                    }
                }
                null
            }
        }
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-array $reg -> $kinds")
        return kinds.singleOrNull()?.takeIf { it != "?" }
    }

    private fun voidCallResidue(binary: BinaryFile, e: Expr): Boolean {
        var x = e
        while (x is Expr.Use && x.value.def != null) x = x.value.def!!
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-void $e -> $x target=${(x as? Expr.CallResult)?.call?.target?.let { binary.svmMapping().getMethodName(it) }}")
        val call = (x as? Expr.CallResult)?.call?.target ?: return false
        val info = binary.svmMapping().getMethodInfo(call) ?: return false
        if (isUserClass(binary, info.className)) return false
        at(binary, call)?.let {
            if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-void-callee ${it.owner}.${it.name} ${it.descriptor} ret=${it.returnType}")
            return it.returnType == "void" }
        // 重载没能区分时：同名重载全部返回 void 也足以判定
        val jdk = PlatformJdk.homeFor(binary)
        val all = (jdk?.let { PlatformMethodLines.methodsFromJdk(info.className, it) } ?: PlatformMethodLines.methods(info.className)).filter { it.name == info.methodName }
        return all.isNotEmpty() && all.all { it.descriptor.endsWith(")V") }
    }

    /** 返回值按写入方式分类：未写 → void，32 位写入 → int，符号扩展/64 位运算 → long */
    internal fun classify(e: Expr, seen: MutableSet<SsaValue>): String? = when (e) {
        // Only the untouched return register implies no return value. A copied parameter
        // (including this) needs argument/type evidence; it is not a void return.
        is Expr.Entry -> if (e.loc == Loc.Reg("rax")) "void" else "any"
        is Expr.Use -> if (!seen.add(e.value)) "any" else if (e.value.isPhi) e.value.phiInputs!!.values.map { classify(it, seen) }.let { ks ->
            if (null in ks) null else ks.filterNotNull().filter { it != "any" }.distinct().singleOrNull() ?: if (ks.all { it == "any" }) "any" else null
        } else e.value.def?.let { classify(it, seen) }
        is Expr.Ext -> if (!e.signed && e.a.width == 4) "int" else if (e.signed) "long" else null
        is Expr.Const -> if (e.value in Int.MIN_VALUE..Int.MAX_VALUE) "any" else "long"
        is Expr.Binary -> if (e.width == 8 && (e.op in setOf(BinOp.ADD, BinOp.SUB, BinOp.MUL, BinOp.AND, BinOp.OR, BinOp.XOR, BinOp.SHL, BinOp.SAR))) "long" else null
        is Expr.CallResult -> "any"
        // 条件选择：两个分支各自分类，一致(或一边不定)取之
        is Expr.Select -> { val a = classify(e.yes, seen); val b = classify(e.no, seen)
            when { a == null || b == null -> null; a == b -> a; a == "any" -> b; b == "any" -> a; else -> null } }
        else -> null
    }

    private fun matches(sig: CoreSignature, reads: Map<String, EntryRead>, abi: TargetAbi = TargetAbi.current()): Boolean {
        val locs = sig.locations(abi.defaultStackParamBase, abi)
        if (locs.isEmpty() && (sig.params.isNotEmpty())) return false
        val used = locs.mapNotNull { (it.first as? Loc.Reg)?.name }.toSet()
        // 读了签名之外的参数寄存器：不是这个重载
        if (reads.keys.any { it !in used }) return false
        for ((loc, type) in locs) {
            val r = reads[(loc as? Loc.Reg)?.name ?: continue] ?: continue   // 没读到不能否定(可能直接转交)；栈上实参不看
            val ok = when (type) {
                "double", "float" -> r.width == 16
                "long" -> r.width == 8 && !r.pointer
                "int", "char", "short", "byte", "boolean" -> r.width <= 4 && !r.pointer
                else -> r.width == 8   // 引用
            }
            if (!ok) return false
        }
        return true
    }

    fun fromDescriptor(owner: String, name: String, descriptor: String, isStatic: Boolean, isPublic: Boolean): CoreSignature {
        val types = ArrayList<String>(); var at = 1
        while (descriptor[at] != ')') {
            val start = at
            while (descriptor[at] == '[') at++
            at = if (descriptor[at] == 'L') descriptor.indexOf(';', at) + 1 else at + 1
            types.add(ClassNameUtils.descriptorToType(descriptor.substring(start, at)))
        }
        val ret = descriptor.substringAfter(')').let { if (it == "V") "void" else ClassNameUtils.descriptorToType(it) }
        return CoreSignature(owner, name, types, ret, isStatic, isPublic, descriptor)
    }

    /** Load width alone does not distinguish byte/boolean, char/short, or integer/floating storage.
     * A copy of floating bits can use general registers without any floating operation.
     * Prefer an independently observed, unanimous array type of the same storage width.
     * Positive floating-use evidence is not discarded for an integer interpretation.
     */
    internal fun observedArrayStorage(raw: String, observed: Set<String>): Boolean {
        val actual = observed.singleOrNull() ?: return false
        return when (raw) {
            "byte[]", "boolean[]" -> actual == "byte[]" || actual == "boolean[]"
            "short[]", "char[]" -> actual == "short[]" || actual == "char[]"
            "int[]" -> actual == "float[]"
            "long[]" -> actual == "double[]"
            else -> false
        }
    }

    /** 8 字节的非指针参数也可能是 long，不能把调用处已确定的整数事实过滤掉。 */
    internal fun constructorParamType(raw: String, observed: String?, nullArgument: Boolean = false,
                                      gcReference: Boolean = false): String {
        // A GC object root proves reference kind, not a nominal class. Preserve
        // stronger call-site types; contradictory scalar evidence is rejected.
        if (gcReference) {
            if (raw in ProgramFacts.PRIMITIVE || observed in ProgramFacts.PRIMITIVE) return "?"
            if (raw == "?" || raw == "long?") return observed ?: "java.lang.Object"
        }
        return when (raw) {
        "long?" -> when {
            observed == null -> "?"
            observed in setOf("boolean", "byte", "short", "char", "int", "long") -> "long"
            observed !in ProgramFacts.PRIMITIVE -> observed
            else -> "?"
        }
        "?" -> observed?.takeIf { it !in ProgramFacts.PRIMITIVE } ?: "?"
        "?u" -> unusedParameterType(observed, nullArgument)
        // Array-shaped loads can read object fields or compressed references, just as in ordinary methods.
        else -> if (observed != null && raw.endsWith("[]") && observed !in ProgramFacts.PRIMITIVE &&
            (!observed.endsWith("[]") || raw == "int[]" && observed.removeSuffix("[]") !in ProgramFacts.PRIMITIVE ||
                observedArrayStorage(raw, setOf(observed)))) observed else raw
    }

    }

    /** An ABI hole is never read. Object can carry a proved null reference there
     * without inventing a concrete class; conflicting scalar evidence stays unknown. */
    private fun unusedParameterType(observed: String?, nullArgument: Boolean): String = when {
        nullArgument && observed in ProgramFacts.PRIMITIVE -> "?"
        observed != null -> observed
        nullArgument -> "java.lang.Object"
        else -> "int"
    }

    /** Preserve physical ABI locations, but don't assign scalar meaning to an
     * untouched slot when callers pass a reference. Used scalar slots retain
     * their independent instruction proof, even if a caller is contradictory. */
    internal fun nativeParameterType(native: String, unused: Boolean, observed: String?, nullArgument: Boolean): String =
        if (unused && (nullArgument || observed != null && observed !in ProgramFacts.PRIMITIVE))
            unusedParameterType(observed, nullArgument) else native

    /** A four-byte reference store may encode an otherwise unchanged parameter. */
    internal fun constructorStoredParameter(value: Expr, width: Int, parameters: Map<Loc, String>): Loc? {
        fun entry(e: Expr) = (trace(e, HashSet()) as? Traced.At)?.entry?.loc
        entry(value)?.takeIf { it in parameters }?.let { return it }
        if (width != 4) return null
        fun low(e: Expr): Expr {
            var x = e
            while (true) x = when {
                x is Expr.Use && x.value.def != null -> x.value.def!!
                x is Expr.Trunc && x.width >= 4 -> x.a
                x is Expr.Ext && !x.signed && x.a.width >= 4 -> x.a
                else -> return x
            }
        }
        fun compressedParam(e: Expr, seen: MutableSet<SsaValue>): Loc? {
            val u = low(e)
            if (u is Expr.Use && u.value.isPhi) {
                if (!seen.add(u.value)) return null
                val arms = u.value.phiInputs?.values?.filter { !(it is Expr.Use && it.value === u.value) }.orEmpty()
                if (arms.isEmpty()) return null
                var found: Loc? = null
                for (arm in arms) {
                    val loc = compressedParam(arm, HashSet(seen)) ?: return null
                    if (found == null) found = loc else if (found != loc) return null
                }
                return found
            }
            val shift = u as? Expr.Binary ?: return null
            if (shift.width != 8 || shift.op != BinOp.SHR || low(shift.b) != Expr.Const(3, 8)) return null
            val sub = low(shift.a) as? Expr.Binary ?: return null
            if (sub.width != 8 || sub.op != BinOp.SUB || !TargetAbi.isHeapBaseEntry(low(sub.b))) return null
            if (sub.a.width != 8) return null
            val loc = ArgumentFlow.parameters(sub.a, parameters.keys)?.singleOrNull() ?: return null
            val type = parameters[loc] ?: return null
            return loc.takeIf { type !in ProgramFacts.PRIMITIVE && type !in setOf("?", "long?", "?u", "void", "any", "const", "null", "ref?") }
        }
        return compressedParam(value, HashSet())
    }

    /**
     * 构造工厂(分配 + 构造函数)：FactoryMethodHolder.<类名>_constructor_<哈希>。
     * 构造函数重载按工厂方法体内 <init> 帧的源码行号选择；结果是新对象。
     */
    private fun factory(binary: BinaryFile, target: Long, name: String): CoreSignature? {
        val (simple, isG25) = PlatformConstructorFactories.extractSimpleClassName(name) ?: return null
        val mapping = binary.svmMapping()
        val stacks = mapping.getAllInlineContextsForRange(target, mapping.getNextMethodAddr(target)).values
        val frames = stacks.flatten()
        // 只取紧挨着工厂方法的那一层：工厂直接调用的构造函数(它可能再委托给别的构造函数)
        val inits = stacks.mapNotNull { st -> st.getOrNull(st.size - 2) }
            .filter { it.methodName == "<init>" && PlatformConstructorFactories.ownerMatchesSimple(it.className, simple, isG25) }
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-factory $name frames=${frames.map { "${it.qualifiedName}:${it.sourceLineNumber}" }.distinct().take(20)}")
        // 构造整个内联、工厂里没有调用时就没有 <init> 帧：按工厂方法名里的类名找唯一的用户类，或按分配返回类型找已验真的运行时依赖类
        val owner = inits.map { it.className }.distinct().singleOrNull()
            ?: Hubs.of(binary).allHubs().map { it.name }.filter { PlatformConstructorFactories.ownerMatchesSimple(it, simple, isG25) && isUserClass(binary, it) }.singleOrNull()
            ?: io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)?.let { flow ->
                io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.forFlow(binary, flow).returnedType()
                    ?.takeIf { PlatformConstructorFactories.ownerMatchesSimple(it, simple, isG25) && RuntimeDependencies.contains(binary, it) }
            }
            ?: return PlatformConstructorFactories.signature(binary, target, name)
        RuntimeDependencies.methods(binary, owner)?.let { methods ->
            val lines = inits.filter { it.className == owner && it.sourceLineNumber > 0 }.map { it.sourceLineNumber }.toSet()
            val reads = entryReads(binary, target)
            // Full owner + parameter digest is declaration evidence from SVM,
            // like a bound reflection descriptor. Do not require re-proving a
            // complex allocation graph just to recover that declaration. The
            // compiler's throwing variant must not become an ordinary new.
            val holder = mapping.getMethodInfo(target)?.className.orEmpty()
            val allowThrow = holder == "com.oracle.svm.core.code.FactoryThrowMethodHolder" &&
                Hubs.of(binary).isSubtype(owner, "java.lang.Throwable")
            val abi = TargetAbi.of(binary)
            if (reads != null && PlatformJdk.homeFor(binary) != null)
                RuntimeMethodSignatures.factory(owner, name, holder, methods, allowNonPublic = true, allowThrowHolder = allowThrow) {
                it.locations(abi).all { loc -> loc.first is Loc.Reg } && matches(it, reads, abi)
            }?.let {
                RuntimeDependencies.recordBinding(binary, target, it, lines, "constructor-factory-hash")
                return it
            }
            return null
        }
        if (RuntimeDependencies.contains(binary, owner)) return null
        if (isUserClass(binary, owner)) return userFactory(binary, target, owner, stacks)
        val lines = inits.filter { it.className == owner && it.sourceLineNumber > 0 }.map { it.sourceLineNumber }.toSet()
        val shapes = shapes(binary, owner, "<init>")
        if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-factory $name owner=$owner lines=$lines shapes=${shapes.map { it.descriptor to it.lines }}")
        val shape = shapes.singleOrNull() ?: shapes.filter { it.lines.containsAll(lines) && lines.isNotEmpty() }.singleOrNull() ?: return null
        val sig = fromDescriptor(owner, "<init>", shape.descriptor, true, shape.isPublic)
        return sig.copy(returnType = owner)
    }

    internal fun hasVerifiedEmptyRecordCtor(binary: BinaryFile): Boolean {
        val jdk = PlatformJdk.homeFor(binary)
        val methods = jdk?.let { io.vlinx.image.analyzer.codegen.PlatformBytecode.methodsFromJdk("java.lang.Record", it) }
            ?: io.vlinx.image.analyzer.codegen.PlatformBytecode.methods("java.lang.Record")
        val ctor = methods.filter { it.name == "<init>" }.singleOrNull() ?: return false
        if (ctor.descriptor != "()V" || ctor.hasExceptionHandlers) return false
        val ins = ctor.instructions
        return ins.size == 3 &&
            ins[0].opcode == 42 &&
            ins[1].opcode == 183 && ins[1].member?.let {
                it.owner == "java.lang.Object" && it.name == "<init>" && it.descriptor == "()V"
            } == true &&
            ins[2].opcode == 177
    }

    /**
     * 用户类的构造工厂：分配 + 内联的构造方法。构造方法先调父类构造(JDK 父类的构造只认无参的)，
     * 支持工厂形参赋值；常量赋值另须独立证明字段类型、对象身份及无条件执行。
     * 还原出的构造方法登记到 ProgramFacts，由类声明输出。
     */
    private fun userFactory(binary: BinaryFile, target: Long, owner: String, stacks: Collection<List<io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame>>): CoreSignature? {
        val raw0 = rawUser(binary, target, false) ?: return dbgNull("uf1")
        // 8 字节、不解引用的形参：按调用处实参区分整数与引用
        val facts = ProgramFacts.of(binary)
        val raw = raw0.first.mapIndexed { i, t -> constructorParamType(t, facts.argType(target, i), facts.hasNullArgument(target, i)) } to raw0.second
        // 形参类型还不知道：先给出返回类型确定(就是这个类)的临时签名，调用处据此登记实参类型，下一轮再定
        if (raw.first.any { it == "?" || it == "long?" }) {
            // Analyze the body for constraints even when every caller passes null.
            // Emission still requires a complete signature and proven object ownership.
            val parent = Hubs.of(binary).hub(owner)?.superName
            if (parent == "java.lang.Object" || (parent == "java.lang.Record" && hasVerifiedEmptyRecordCtor(binary)) ||
                parent != null && isUserClass(binary, parent) && !RuntimeDependencies.contains(binary, parent))
                // Unknown argument types request more evidence; they do not
                // disprove the field-only model once those types become known.
                facts.recordCoreConstructor(target, owner, requiresFullBody = false)
            return CoreSignature(owner, "<init>", raw.first.map { if (it == "long?") "?" else it }, owner, true, true)
        }
        val mapping = binary.svmMapping()
        // 父类构造：紧挨着本类 <init> 帧之下的那一帧
        var superFrames = stacks.mapNotNull { st ->
            val i = st.indexOfFirst { it.className == owner && it.methodName == "<init>" }
            if (i > 0) st[i - 1] else null
        }.filter { it.methodName == "<init>" }
        val hubs = Hubs.of(binary)
        val directSuper = hubs.hub(owner)?.superName ?: return dbgNull("uf3")
        val ancestors = hubs.superChain(owner).drop(1)
        // A remaining ancestor constructor call is not an inlined field-only
        // initializer. Let the core prove allocation ownership and call ordering.
        if (ancestors.any { isUserClass(binary, it) && !RuntimeDependencies.contains(binary, it) }) {
            val graph = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target)
            if (graph != null) {
                val body = try { SsaBuilder(graph, TargetAbi.of(binary)).build() } catch (_: Exception) { null }
                if (body?.blocks?.values?.flatMap { it.stmts }?.filterIsInstance<Stmt.Call>()?.any { call ->
                        call.site.target?.let(mapping::getMethodInfo)?.let {
                            it.methodName == "<init>" && it.className in ancestors &&
                                isUserClass(binary, it.className) && !RuntimeDependencies.contains(binary, it.className)
                        } == true
                    } == true) {
                    facts.recordCoreConstructor(target, owner)
                    return CoreSignature(owner, "<init>", raw.first, owner, true, true)
                }
            }
        }
        val userSupers = ancestors.takeWhile { isUserClass(binary, it) && !RuntimeDependencies.contains(binary, it) }
        val flattenSupers = userSupers.isNotEmpty() && superFrames.isNotEmpty()
        val superClass = if (flattenSupers) {
            val platform = ancestors.getOrNull(userSupers.size) ?: return dbgNull("uf3b")
            superFrames = ConstructorSuperChain.platformFrames(owner, userSupers + platform, stacks)
            if (superFrames.isEmpty()) return dbgNull("uf4chain")
            platform
        } else directSuper
        val isRuntimeDepSuper = RuntimeDependencies.contains(binary, superClass)
        val superChain = if (isRuntimeDepSuper) hubs.superChain(superClass).takeWhile { it != "java.lang.Object" } else listOf(superClass)
        val superChainSet = superChain.toSet()
        val abi = TargetAbi.of(binary)
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binary, target) ?: return dbgNull("uf9")
        val ssa = try { SsaBuilder(flow, abi).build() } catch (t: Throwable) { return dbgNull("uf10") }
        var superShape: io.vlinx.image.analyzer.codegen.PlatformMethodLines.Shape? = null
        var superArgStore: Stmt.Store? = null
        var superConcatProved = false
        val isEmptyRecordSuper = superClass == "java.lang.Record" && hasVerifiedEmptyRecordCtor(binary)
        val superCall = if (superClass == "java.lang.Object" || isEmptyRecordSuper || (isUserClass(binary, superClass) && !isRuntimeDepSuper)) {
            if (isEmptyRecordSuper) {
                if (superFrames.any { it.className != "java.lang.Record" }) return dbgNull("uf4")
            } else if (superFrames.isNotEmpty()) {
                return dbgNull("uf4")
            }
            ""
        } else {
            val allSuperShapes = shapes(binary, superClass, "<init>")
            val shape = if (superFrames.isNotEmpty()) {
                if (superFrames.any { it.className != superClass }) return dbgNull("uf6")
                val superLines = superFrames.map { it.sourceLineNumber }.filter { it > 0 }.toSet()
                if (superLines.isNotEmpty()) {
                    allSuperShapes.filter { it.lines.containsAll(superLines) }.singleOrNull()
                } else {
                    allSuperShapes.singleOrNull()
                } ?: return dbgNull("uf7")
            } else if (isRuntimeDepSuper) {
                // Direct non-inlined call to superClass.<init>, or fully inlined unique `()V` super constructor
                // proved by JAR bytecode (`inlinedCtorDefaults`) or ancestor `<init>` inline frames.
                val directSuperDesc = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>()
                    .mapNotNull { c ->
                        val tgt = c.site.target ?: return@mapNotNull null
                        val ci = mapping.getMethodInfo(tgt) ?: return@mapNotNull null
                        if (ci.className == superClass && ci.methodName == "<init>") at(binary, tgt)?.descriptor else null
                    }.distinct().singleOrNull()
                if (directSuperDesc != null) {
                    allSuperShapes.firstOrNull { it.descriptor == directSuperDesc } ?: return dbgNull("uf7")
                } else {
                    val onlyNoArg = allSuperShapes.singleOrNull()?.takeIf { it.descriptor == "()V" }
                    val hasAncestorFrame = stacks.any { st ->
                        st.any { it.methodName == "<init>" && it.className in superChainSet }
                    }
                    val allDefaultsProved = onlyNoArg != null &&
                        RuntimeDependencyFields.of(binary).inlinedCtorDefaults(superChain).classes.containsAll(superChain)
                    if (onlyNoArg != null && (hasAncestorFrame || allDefaultsProved)) onlyNoArg else return dbgNull("uf5")
                }
            } else return dbgNull("uf5")
            superShape = shape
            // The bridge below invokes the proven no-argument platform constructor.
            // Parameterized platform initialization must retain its own arguments.
            if (flattenSupers && shape.descriptor != "()V") return dbgNull("uf7chain")
            if (shape.descriptor == "()V") "super(); " else "?"
        }
        fun callRetIp(addr: Long): Long = abi.callReturnIp(addr, flow)
        // 父类构造里的最后一次调用(帧里有 JDK/依赖父类的 <init>，或直接调用父类 <init>)
        val superSite = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().filter { c ->
            val st = mapping.getInlineStack(callRetIp(c.site.address))
            val inStack = st?.any { it.methodName == "<init>" && (it.className == superClass || (isRuntimeDepSuper && it.className in superChainSet)) } == true
            val direct = isRuntimeDepSuper && c.site.target?.let(mapping::getMethodInfo)?.let {
                it.methodName == "<init>" && it.className in superChainSet
            } == true
            inStack || direct
        }.maxByOrNull { it.address }
        val superCallAt = superSite?.address ?: if (superCall.isEmpty() || (isRuntimeDepSuper && superCall == "super(); ")) 0L else return dbgNull("uf11")
        val superReceiver = superSite?.site?.let { site ->
            site.target?.let { at(binary, it) }?.takeIf { !it.isStatic && hubs.isSubtype(owner, it.owner) }
                ?.locations(abi.defaultStackParamBase, abi)?.firstOrNull()?.first?.let(site.env::get)
        }
        val factoryExits = ssa.blocks.values.flatMap { it.stmts }.mapNotNull { st ->
            when (st) {
                is Stmt.Return -> st to (st.env[abi.intRetLoc] ?: Expr.Unknown("factory return", 8))
                is Stmt.Call -> st.site.target?.let(mapping::getMethodName)
                    ?.takeIf { it.startsWith("com.oracle.svm.core.snippets.ExceptionUnwind.unwindException") }
                    ?.let { st to (st.site.env[abi.intArg(0)] ?: Expr.Unknown("factory throw", 8)) }
                else -> null
            }
        }
        val params = raw.first
        val general = abi.javaIntParams
        val parameterTypes = general.take(params.size).mapIndexed { i, reg -> Loc.Reg(reg) as Loc to params[i] }.toMap()
        fun paramOf(v: Expr, width: Int): Int? = (constructorStoredParameter(v, width, parameterTypes) as? Loc.Reg)?.name
            ?.let { general.indexOf(it) }?.takeIf { it in params.indices }
        // 带一个参数的 JDK 父类构造：父类构造阶段里写进对象的形参恰有一个，且类型与父类构造的形参一致，就是 super(它)
        val superText = if (superCall != "?") superCall else {
            val sp = fromDescriptor(superClass, "<init>", superShape!!.descriptor, false, true).params
            if (sp.size != 1) return dbgNull("uf8")
            val stores = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Store>()
            val used = stores.filter { it.address < superCallAt }.mapNotNull { paramOf(it.value, it.width) }.toSet()
            if (used.size == 1) {
                val k = used.single()
                if (params[k] != sp[0] && !Hubs.of(binary).isSubtype(params[k], sp[0])) return dbgNull("uf8c")
                "super(arg$k); "
            } else if (used.isEmpty() && sp[0] == "java.lang.String") {
                // Graal 把各调用处都相同的常量实参折进了工厂：父类构造拿到的是那个字符串常量；
                // 或者是经内联拼接(如 super("order not found: " + arg0))构造出的字符串。
                val consts = stores.mapNotNull { st -> heapString(binary, st.value)?.let { st to it } }
                val singleConst = consts.singleOrNull()
                if (singleConst != null) {
                    superArgStore = singleConst.first
                    "super(\"" + singleConst.second.replace("\\", "\\\\").replace("\"", "\\\"") + "\"); "
                } else {
                    val concat = CorePipeline.extractStringConcatSuperArg(binary, target, owner, superCallAt, params) ?: return dbgNull("uf8d")
                    superArgStore = stores.firstOrNull { it.address == concat.second }
                    superConcatProved = true
                    if (concat.third) {
                        facts.recordFactoryThrowTemplate(target, concat.first)
                        "super(arg0); "
                    } else {
                        "super(${concat.first}); "
                    }
                }
            } else return dbgNull("uf8b")
        }
        val assigns = LinkedHashMap<Long, String>()
        val fieldStores = ArrayList<Triple<Long, Int, String>>()
        val noOwnInstanceFields = superConcatProved &&
            hubs.instanceSize(owner) != null && hubs.instanceSize(owner) == hubs.instanceSize(superClass)
        if (isRuntimeDepSuper && superText == "super(); " && !noOwnInstanceFields) {
            // Prove every call, helper allocation, and store when extending a RuntimeDependencies superclass
            // (e.g. `OncePerRequestFilter` -> `GenericFilterBean.<init>` with `LogFactory.getLog` + `new HashSet<>()`).
            val depFields = RuntimeDependencyFields.of(binary)
            val defaults = depFields.inlinedCtorDefaults(superChain)
            val allocation = io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.forFlow(binary, flow)
            val superSize = hubs.instanceSize(superClass)?.toLong()
            val verifiedSuperCalls = HashSet<CallSite>()
            val verifiedSuperHelperClasses = LinkedHashSet<String>()
            verifiedSuperHelperClasses.addAll(defaults.emptyAllocTypes)
            if ("java.util.HashSet" in defaults.emptyAllocTypes || "java.util.LinkedHashSet" in defaults.emptyAllocTypes) {
                verifiedSuperHelperClasses.add("java.util.HashMap")
                if ("java.util.LinkedHashSet" in defaults.emptyAllocTypes) verifiedSuperHelperClasses.add("java.util.LinkedHashMap")
            }

            fun slowAllocClass(site: CallSite): String? {
                val targetName = site.target?.let(mapping::getMethodName) ?: return null
                if (!io.vlinx.image.analyzer.meta.svm.SvmRuntimeStubs.isSlowAllocation(targetName)) return null
                val hub = constantOf(site.env[abi.intArg(0)] ?: return null) ?: return null
                val info = binary.getInstanceFromHeap(((hub and 0xffffffffL) ushr 5) shl 3)?.value
                    as? io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo ?: return null
                return ClassNameUtils.descriptorToType(info.name)
            }

            fun isDefaultAllowedHelperClass(cls: String): Boolean {
                if (cls in verifiedSuperHelperClasses) return true
                if (defaults.selfLambdaOwners.any { LambdaNames.isLambdaOf(cls, it) }) return true
                if (defaults.arrayAllocs.isNotEmpty() && cls.endsWith("[]")) return true
                if (defaults.factoryValues.any { fv -> cls == fv.returnType || depFields.isAssignable(cls, fv.returnType) }) return true
                return false
            }

            // 1. Verify all calls in the factory belong to `superClass.<init>`, verified super helpers, or SVM runtime stubs.
            for (b in ssa.blocks.values) for (st in b.stmts) {
                if (st !is Stmt.Call) continue
                val site = st.site
                val retIp = callRetIp(site.address)
                val stack = mapping.getInlineStack(retIp)
                val inSuperStack = stack?.any { it.methodName == "<init>" && it.className in superChainSet } == true
                val allocCls = slowAllocClass(site)
                if (allocCls != null) {
                    if (allocCls == owner) continue
                    if (inSuperStack || isDefaultAllowedHelperClass(allocCls)) {
                        verifiedSuperHelperClasses.add(allocCls)
                        verifiedSuperCalls.add(site)
                        continue
                    }
                    return dbgNull("uf12alloc")
                }
                val calleeInfo = site.target?.let(mapping::getMethodInfo)
                val isFactoryMethod = calleeInfo != null && calleeInfo.className == "com.oracle.svm.core.code.FactoryMethodHolder"
                if (calleeInfo != null && calleeInfo.className.startsWith("com.oracle.svm.") && !isFactoryMethod) continue
                val isDirectSuperInit = calleeInfo != null && calleeInfo.methodName == "<init>" && calleeInfo.className in superChainSet
                if (inSuperStack || isDirectSuperInit) {
                    verifiedSuperCalls.add(site)
                    continue
                }
                // Bytecode-proved constructor default factory/log/classLoader calls when inline stack is absent.
                val calleeSig = site.target?.let { at(binary, it) }
                val matchesDefaultCall = calleeInfo != null && (
                    (defaults.logInterfaces.isNotEmpty() && calleeSig != null &&
                        defaults.logInterfaces.any { depFields.isAssignable(calleeSig.returnType, it) }) ||
                    (defaults.hasClassLoaderOfSelf &&
                        ((calleeInfo.className == "java.lang.Class" && calleeInfo.methodName == "getClassLoader") ||
                            (calleeInfo.className == "org.springframework.util.ClassUtils" && calleeInfo.methodName == "getDefaultClassLoader"))) ||
                    defaults.factoryValues.any { fv ->
                        (calleeInfo.className == fv.owner && calleeInfo.methodName == fv.name) ||
                            (calleeSig != null && depFields.isAssignable(calleeSig.returnType, fv.returnType))
                    }
                )
                if (matchesDefaultCall) {
                    verifiedSuperCalls.add(site)
                    continue
                }
                return dbgNull("uf12call")
            }

            // 2. Collect SSA root allocation types from `+0` header writes, TLAB-coalesced sub-allocations,
            //    slowPath allocations, and factory returns.
            fun unwrapCopy(e: Expr): Expr {
                var x = e; var n = 0
                while (n++ < 32) {
                    val cx = x
                    x = when {
                        cx is Expr.Use && cx.value.def != null && cx.value.def !is Expr.Load -> cx.value.def!!
                        cx is Expr.Use && cx.value.isPhi -> {
                            val ins = cx.value.phiInputs!!.values.filter { !(it is Expr.Use && it.value === cx.value) }.distinct()
                            ins.singleOrNull() ?: return cx
                        }
                        else -> return cx
                    }
                }
                return x
            }
            fun splitAddrConstOffset(e: Expr): Pair<Expr, Long>? {
                var cur = unwrapCopy(e)
                var totalOff = 0L
                var hops = 0
                while (hops++ < 16) {
                    cur = unwrapCopy(cur)
                    if (cur is Expr.Binary && cur.op == BinOp.ADD) {
                        val cB = constantOf(cur.b)
                        if (cB != null) { totalOff += cB; cur = cur.a; continue }
                        val cA = constantOf(cur.a)
                        if (cA != null) { totalOff += cA; cur = cur.b; continue }
                        return null
                    }
                    break
                }
                return cur to totalOff
            }
            val headerTypeByRoot = HashMap<SsaValue, String>()
            for (b in ssa.blocks.values) for (st in b.stmts) {
                if (st !is Stmt.Store || st.width !in setOf(4, 8)) continue
                var t = st.target; while (t is Expr.Use && t.value.def != null && t.value.def !is Expr.Load) t = t.value.def!!
                if (containsReg(t, abi.threadReg) || containsReg(t, abi.stackPtrReg)) continue
                val (baseExpr, off) = splitAddrConstOffset(t) ?: continue
                if (off != 0L) continue
                val hdr = constantOf(st.value) ?: continue
                val hCls = hubs.hubOfHeader(hdr)?.name ?: continue
                if (hCls != owner) {
                    if (isDefaultAllowedHelperClass(hCls)) verifiedSuperHelperClasses.add(hCls)
                    else return dbgNull("uf12hdr")
                }
                val baseRoot = unwrapCopy(baseExpr)
                if (baseRoot is Expr.Use) headerTypeByRoot[baseRoot.value] = hCls
            }
            val returnedValues = factoryExits.mapNotNull { (exitSt, expr) ->
                if (exitSt is Stmt.Return) (unwrapCopy(expr) as? Expr.Use)?.value else null
            }.toSet()
            fun baseAllocClassOf(e: Expr, seen: MutableSet<SsaValue> = HashSet()): String? {
                val u = unwrapCopy(e)
                return when (u) {
                    is Expr.CallResult -> if (TargetAbi.isIntReturn(u.loc)) slowAllocClass(u.call) else null
                    is Expr.Use -> {
                        if (u.value in returnedValues) return owner
                        headerTypeByRoot[u.value]?.let { return it }
                        if (!u.value.isPhi || !seen.add(u.value)) return null
                        val arms = u.value.phiInputs!!.values
                            .filter { !(it is Expr.Use && it.value === u.value) }
                            .map { baseAllocClassOf(it, HashSet(seen)) }
                        if (arms.isEmpty() || arms.any { it == null }) null else arms.distinct().singleOrNull()
                    }
                    else -> null
                }
            }
            val ownerSize = hubs.instanceSize(owner)?.toLong()
            // TLAB-coalesced sub-allocations on `owner`: subOff -> (helperClass, helperSize)
            val coalescedSubAllocs = LinkedHashMap<Long, Pair<String, Long>>()
            if (ownerSize != null) {
                val candSubAllocs = ArrayList<Triple<Long, String, Long>>()
                for (b in ssa.blocks.values) for (st in b.stmts) {
                    if (st !is Stmt.Store || st.width !in setOf(4, 8)) continue
                    var t = st.target; while (t is Expr.Use && t.value.def != null && t.value.def !is Expr.Load) t = t.value.def!!
                    if (containsReg(t, abi.threadReg) || containsReg(t, abi.stackPtrReg)) continue
                    val (baseExpr, subOff) = splitAddrConstOffset(t) ?: continue
                    if (subOff < ownerSize || subOff % 8L != 0L) continue
                    val baseCls = baseAllocClassOf(baseExpr) ?: flow.instructions[st.address]?.args?.firstOrNull()
                        ?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::memory)
                        ?.let { mem -> allocation.typeAt(st.address, io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(mem.base)) }
                        ?.let(ClassNameUtils::descriptorToType)
                    if (baseCls != owner) continue
                    val hdr = constantOf(st.value) ?: continue
                    val hCls = hubs.hubOfHeader(hdr)?.name ?: continue
                    if (!isDefaultAllowedHelperClass(hCls)) return dbgNull("uf12hdr")
                    val hSize = hubs.instanceSize(hCls)?.toLong() ?: continue
                    if (hSize < 8L) continue
                    verifiedSuperHelperClasses.add(hCls)
                    candSubAllocs.add(Triple(subOff, hCls, hSize))
                }
                for ((subOff, hCls, hSize) in candSubAllocs.sortedBy { it.first }) {
                    val overlaps = coalescedSubAllocs.any { (prevOff, prev) ->
                        subOff > prevOff && subOff < prevOff + prev.second
                    }
                    if (!overlaps) coalescedSubAllocs[subOff] = hCls to hSize
                }
            }
            fun allocClassOf(e: Expr, seen: MutableSet<SsaValue> = HashSet()): String? {
                val u = unwrapCopy(e)
                if (u is Expr.Binary && u.op == BinOp.ADD && coalescedSubAllocs.isNotEmpty()) {
                    val split = splitAddrConstOffset(u)
                    if (split != null && baseAllocClassOf(split.first, HashSet(seen)) == owner) {
                        coalescedSubAllocs[split.second]?.let { return it.first }
                    }
                }
                return baseAllocClassOf(u, seen)
            }
            fun unwrapCompressed(e: Expr): Expr {
                var x = e; var n = 0
                while (n++ < 24) {
                    val cx = x
                    x = when {
                        cx is Expr.Use && cx.value.def != null && cx.value.def !is Expr.Load -> cx.value.def!!
                        cx is Expr.Use && cx.value.isPhi -> {
                            val nonZero = cx.value.phiInputs!!.values.filter { !(it is Expr.Use && it.value === cx.value) && constantOf(it) != 0L }
                            nonZero.singleOrNull() ?: return cx
                        }
                        cx is Expr.Trunc && cx.width >= 4 -> cx.a
                        cx is Expr.Ext && !cx.signed && cx.a.width >= 4 -> cx.a
                        cx is Expr.Select && constantOf(cx.yes) == 0L -> cx.no
                        cx is Expr.Select && constantOf(cx.no) == 0L -> cx.yes
                        cx is Expr.Binary && cx.op == BinOp.SHR && constantOf(cx.b) == 3L -> cx.a
                        cx is Expr.Binary && cx.op == BinOp.SUB && (TargetAbi.isHeapBaseEntry(cx.b) ||
                            (cx.b.let { b -> b is Expr.Use && b.value.def?.let(TargetAbi::isHeapBaseEntry) == true })) -> cx.a
                        else -> return cx
                    }
                }
                return x
            }
            fun isCompressedExpr(e: Expr): Boolean {
                var x = e; var n = 0
                while (n++ < 16) {
                    val cx = x
                    x = when {
                        cx is Expr.Use && cx.value.def != null -> cx.value.def!!
                        cx is Expr.Trunc && cx.width >= 4 -> cx.a
                        cx is Expr.Ext && !cx.signed && cx.a.width >= 4 -> cx.a
                        cx is Expr.Binary && cx.op == BinOp.SHR && constantOf(cx.b) == 3L -> return true
                        else -> return false
                    }
                }
                return false
            }
            fun matchesDefaultConst(width: Int, constVal: Long): Boolean {
                if (constVal == 0L) return true
                if ((width to constVal) in defaults.constants) return true
                if (width == 2 && constVal in defaults.booleanConstPairValues) return true
                if (width == 4 && constVal > 0L) {
                    val hOff = (constVal and 0xFFFF_FFFFL) shl 3
                    val hCls = try { binary.heapObjectClassName(hOff) } catch (_: Throwable) { null }
                    if (hCls != null) {
                        if (defaults.logInterfaces.any { depFields.isAssignable(hCls, it) }) return true
                        if (defaults.singletonTypes.any { depFields.isAssignable(hCls, it) }) return true
                        if (defaults.factoryValues.any { depFields.isAssignable(hCls, it.returnType) }) return true
                        if (defaults.hasClassLoaderOfSelf && depFields.isAssignable(hCls, "java.lang.ClassLoader")) return true
                        if (hCls == "java.lang.String") {
                            val txt = (binary.getInstanceFromHeap(hOff)?.value
                                as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
                            if (txt != null && txt in defaults.stringLiterals) return true
                        }
                        if (hCls.startsWith("[") && defaults.arrayAllocs.isNotEmpty()) return true
                    }
                }
                if (width == 8) {
                    val lo = constVal and 0xFFFF_FFFFL
                    val hi = (constVal ushr 32) and 0xFFFF_FFFFL
                    if (matchesDefaultConst(4, lo) && matchesDefaultConst(4, hi)) return true
                }
                return false
            }
            fun isSuperInitValue(e: Expr, width: Int, seen: MutableSet<SsaValue> = HashSet()): Boolean {
                val c = constantOf(e)
                if (c != null) return matchesDefaultConst(width, c)
                val u = unwrapCompressed(e)
                if (u is Expr.CallResult && u.call in verifiedSuperCalls) return true
                val aCls = allocClassOf(u)
                if (aCls != null && aCls in verifiedSuperHelperClasses) return true
                if (coalescedSubAllocs.isNotEmpty()) {
                    // Handle `((ownerBase - r14) + subOff) >>> 3` and `((ownerBase - r14) >>> 3) + (subOff / 8)`
                    val split = splitAddrConstOffset(u)
                    if (split != null && split.second > 0L) {
                        val baseUnwrapped = unwrapCompressed(split.first)
                        if (baseAllocClassOf(baseUnwrapped) == owner) {
                            val byteOff = if (isCompressedExpr(split.first)) split.second * 8L else split.second
                            val subInfo = coalescedSubAllocs[byteOff]
                            if (subInfo != null && subInfo.first in verifiedSuperHelperClasses) return true
                        }
                    }
                }
                if (u is Expr.Use && u.value.isPhi && seen.add(u.value)) {
                    val arms = u.value.phiInputs!!.values.filter { !(it is Expr.Use && it.value === u.value) }
                    return arms.isNotEmpty() && arms.all { isSuperInitValue(it, width, HashSet(seen)) }
                }
                if (u is Expr.Load && u.width == 4) {
                    val hOff = heapOffsetOf(u.address)
                    if (hOff != null && StaticFields.of(binary).locate(hOff, 4) != null) {
                        val comp = try { binary.readIntFromHeap(hOff).toLong() and 0xFFFF_FFFFL } catch (_: Throwable) { 0L }
                        if (comp > 0L && matchesDefaultConst(4, comp)) return true
                    }
                }
                return false
            }

            // 3. Classify every non-zero heap store in the factory: super helper store, super field store, or subclass arg store.
            val superAssignedOffsets = HashSet<Long>()
            for (b in ssa.blocks.values) for (st in b.stmts) {
                if (st !is Stmt.Store || st === superArgStore) continue
                var t = st.target; while (t is Expr.Use && t.value.def != null && t.value.def !is Expr.Load) t = t.value.def!!
                if (containsReg(t, abi.threadReg) || containsReg(t, abi.stackPtrReg)) continue
                val split = splitAddrConstOffset(t)
                if (split == null) {
                    if (constantOf(st.value) == 0L) continue
                    return dbgNull("uf12store")
                }
                val (baseExpr, off) = split
                if (off == 0L && t !is Expr.Binary) {
                    if (constantOf(st.value) == 0L) continue
                    if (st.width in setOf(4, 8) && constantOf(st.value)?.let(hubs::hubOfHeader) != null) continue
                    return dbgNull("uf12store")
                }
                if (off < 4 || constantOf(st.value) == 0L) continue
                val targetCls = allocClassOf(baseExpr) ?: flow.instructions[st.address]?.args?.firstOrNull()
                    ?.let(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow::memory)
                    ?.let { mem -> allocation.typeAt(st.address, io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(mem.base)) }
                    ?.let(ClassNameUtils::descriptorToType)
                    ?: return dbgNull("uf12base")
                if (targetCls != owner) {
                    if (targetCls in verifiedSuperHelperClasses && paramOf(st.value, st.width) == null) continue
                    return dbgNull("uf12helper")
                }
                if (ownerSize != null && off >= ownerSize) {
                    val coalesced = coalescedSubAllocs.entries.firstOrNull { (subOff, info) ->
                        off >= subOff && off + st.width <= subOff + info.second
                    }
                    if (coalesced != null && coalesced.value.first in verifiedSuperHelperClasses) {
                        if (paramOf(st.value, st.width) == null) continue
                        return dbgNull("uf12helper")
                    }
                    return dbgNull("uf12")
                }
                // Store into `this` (`owner`):
                val i = paramOf(st.value, st.width) ?: -1
                if (i in params.indices) {
                    if (depFields.fieldAt(superClass, off, st.width) != null) return dbgNull("uf14super")
                    val prev = assigns.put(off, "arg$i")
                    if (prev != null && prev != "arg$i") return dbgNull("uf14")
                    if (prev == null) fieldStores.add(Triple(off, st.width, params[i]))
                    continue
                }
                val inSuperRange = superSize == null || off < superSize
                if (inSuperRange && (isSuperInitValue(st.value, st.width) ||
                        (depFields.fieldAt(superClass, off, st.width) != null && st.address <= superCallAt))) {
                    superAssignedOffsets.add(off)
                    continue
                }
                val fieldType = facts.field(owner, off)?.second
                val constant = if (superSite != null && superReceiver != null && st.address > superCallAt)
                    ConstructorConstants.assignment(ssa, superSite, superReceiver, st, baseExpr, fieldType, factoryExits)
                else null
                if (constant != null) {
                    if (assigns.put(off, constant) != null) return dbgNull("uf14constant")
                    fieldStores.add(Triple(off, st.width, fieldType!!))
                    continue
                }
                return dbgNull("uf12")
            }
            if (assigns.keys.any { it in superAssignedOffsets }) return dbgNull("uf14overlap")
        } else if (!noOwnInstanceFields) for (b in ssa.blocks.values) for (st in b.stmts) {
            if (st !is Stmt.Store || st.address <= superCallAt || st === superArgStore) continue
            var t = st.target; while (t is Expr.Use && t.value.def != null) t = t.value.def!!
            if (t !is Expr.Binary || t.op != BinOp.ADD) continue
            val off = (t.b as? Expr.Const)?.value ?: continue
            if (containsReg(t.a, abi.threadReg) || containsReg(t.a, abi.stackPtrReg)) continue
            // 对象头(类型字)与新对象的清零不是字段赋值
            if (off < 4 || constantOf(st.value) == 0L) continue
            val i = paramOf(st.value, st.width) ?: -1
            if (i !in params.indices) {
                val fieldType = facts.field(owner, off)?.second
                val constant = if (superSite != null && superReceiver != null)
                    ConstructorConstants.assignment(ssa, superSite, superReceiver, st, t.a, fieldType, factoryExits)
                    else null
                if (constant != null) {
                    if (assigns.put(off, constant) != null) return dbgNull("uf14constant")
                    fieldStores.add(Triple(off, st.width, fieldType!!))
                    continue
                }
                // 构造方法体里有运算(不只是把形参存进字段)：整个工厂方法交给核心流水线按构造方法输出。
                // 父类是 JDK 类(除 Object)时父类构造的实参还原不了，不这样做
                if (superText.isNotEmpty()) return dbgNull("uf12")
                ProgramFacts.of(binary).recordCoreConstructor(target, owner)
                return CoreSignature(owner, "<init>", params, owner, true, true)
            }
            if (assigns.put(off, "arg$i") != null) {
                // Equal offsets may belong to distinct allocations (for example array
                // lengths). The simple field-assignment model cannot establish ownership.
                if (superText.isNotEmpty()) return dbgNull("uf14")
                facts.recordCoreConstructor(target, owner)
                return CoreSignature(owner, "<init>", params, owner, true, true)
            }
            fieldStores.add(Triple(off, st.width, params[i]))
        }
        // Do not publish partial field guesses when the factory needs full analysis.
        for ((off, width, type) in fieldStores) facts.recordFieldStore(owner, off, width, type)
        if (flattenSupers) for ((i, parent) in userSupers.withIndex())
            facts.recordConstructorBridge(parent, userSupers.getOrNull(i + 1))
        val constructorSuper = if (flattenSupers) ConstructorSuperChain.call(directSuper) else superText
        val simple = owner.substringAfterLast('.')
        val decl = "$simple(${params.mapIndexed { i, t -> "$t arg$i" }.joinToString()}) { $constructorSuper" +
            assigns.entries.joinToString(" ") { (off, a) -> "this.${Enums.of(binary).fieldName(owner, off)} = $a;" } + " }"
        ProgramFacts.of(binary).recordConstructor(owner, target, decl, parameters = params)
        if (!flattenSupers && superText == "super(); " && superSite != null)
            ConstructorPrefixes.at(binary, target, superSite.address, owner)?.let {
                facts.recordConstructorPrefix(owner, ConstructorPrefixes.Template(superClass, it))
            }
        return CoreSignature(owner, "<init>", params, owner, true, true)
    }

    private fun dbgNull(tag: String): CoreSignature? { if (System.getenv("NIA_SIG_DEBUG") == "1") io.vlinx.logging.Logger.INFO("sig-userfactory fail $tag"); return null }

    /** 压缩引用常量(4 字节写入的值)指向镜像堆里的字符串：它的内容 */
    private fun heapString(binary: BinaryFile, v: Expr): String? {
        val k = constantOf(v) ?: return null
        if (k == 0L) return null
        return (binary.getInstanceFromHeap((k and 0xffffffffL) * 8)?.value as? io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo)?.value
    }

    private fun containsReg(e: Expr, reg: String): Boolean {
        var found = false
        SsaBuilder.rewrite(e) { n -> if (n is Expr.Entry && n.loc == Loc.Reg(reg)) found = true; if (n is Expr.Use && n.value.loc == Loc.Reg(reg) && n.value.def == null) found = true; null }
        return found
    }

    /** 外联拼接助手：方法名里带配方，如 String(IAIAI)；结果是 String */
    internal fun concatRecipe(owner: String, name: String): CoreSignature? {
        if (owner != "com.oracle.svm.enterprise.core.sboutlining.c") return null
        val recipe = Regex("String\\(([AIJCZBSFD]+)\\)").matchEntire(name)?.groupValues?.get(1) ?: return null
        val types = recipe.map { when (it) { 'A' -> "java.lang.Object"; 'I' -> "int"; 'J' -> "long"; 'C' -> "char"; 'Z' -> "boolean"
            'B' -> "byte"; 'S' -> "short"; 'F' -> "float"; else -> "double" } }
        return CoreSignature(owner, "concat", types, "java.lang.String", true, true)
    }
}

/**
 * 构建镜像所用的 JDK。镜像里记录了运行时版本(如 21.0.2+13-LTS)；在 NIA_PLATFORM_JDK
 * 与常见安装目录中找 release 文件版本一致的 JDK。找不到返回 null，调用方退回当前运行时。
 */
object PlatformJdk {
    private val cache = java.util.WeakHashMap<BinaryFile, String?>()

    fun homeFor(binary: BinaryFile): String? = synchronized(cache) {
        if (cache.containsKey(binary)) return cache[binary]
        val version = imageVersion(binary)
        val cands = candidates()
        val home = version?.let { v ->
            cands.firstOrNull { runtimeVersion(it)?.let { r -> r == v || r.startsWith(v) } == true }
                ?: run {
                    // Fall back to a same-major-version JDK (e.g. 21.0.12 for a 21.0.2 binary)
                    // when the exact patch JDK is not installed on the analysis host.
                    val majorPrefix = v.substringBefore('.') + "."
                    cands.firstOrNull { runtimeVersion(it)?.startsWith(majorPrefix) == true }
                }
        }
        cache[binary] = home
        home
    }

    private fun imageVersion(binary: BinaryFile): String? =
        ImageRuntimeProfile.of(binary).javaRuntimeVersion

    private fun candidates(): List<String> {
        val out = LinkedHashSet<String>()
        System.getenv("NIA_PLATFORM_JDK")?.takeIf { it.isNotBlank() }?.let { out.add(it) }
        System.getenv("GRAALVM_HOME")?.takeIf { it.isNotBlank() }?.let { out.add(it) }
        System.getenv("JAVA_HOME")?.takeIf { it.isNotBlank() }?.let { out.add(it) }
        val home = System.getProperty("user.home")
        fun addJdkDir(dir: java.io.File) {
            if (!dir.isDirectory) return
            val macHome = java.io.File(dir, "Contents/Home")
            if (java.io.File(macHome, "release").isFile) out.add(macHome.path)
            else if (java.io.File(dir, "release").isFile) out.add(dir.path)
        }
        for (base in listOf(
            "$home/Soft",
            "$home/.jdks",
            "/usr/lib/jvm",
            "/opt",
            "/Library/Java/JavaVirtualMachines",
            "$home/Library/Java/JavaVirtualMachines",
            "C:\\Program Files\\Java",
            "C:\\Program Files\\GraalVM",
            "D:\\Soft"
        )) {
            java.io.File(base).listFiles()?.filter { it.isDirectory }?.forEach(::addJdkDir)
        }
        java.io.File("/opt/homebrew/opt").listFiles()?.filter { it.isDirectory && it.name.startsWith("openjdk") }?.forEach {
            addJdkDir(java.io.File(it, "libexec/openjdk.jdk"))
        }
        System.getProperty("java.home")?.let { out.add(it) }
        return out.toList()
    }

    private fun runtimeVersion(home: String): String? = try {
        java.io.File(home, "release").readLines().firstOrNull { it.startsWith("JAVA_RUNTIME_VERSION=") }
            ?.substringAfter('=')?.trim('"')?.substringBefore("-")
    } catch (_: Exception) { null }
}
