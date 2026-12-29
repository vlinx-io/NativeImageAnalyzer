package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
import io.vlinx.image.analyzer.binfile.Amd64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.JavaCodeGenerator
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.AnalysisOptions
import io.vlinx.image.analyzer.ir1.analysis.IR1Analyzer
import io.vlinx.image.analyzer.ir1.analysis.RegisterLiveRangeSplitter
import io.vlinx.image.analyzer.ir1.analysis.VariableTable
import io.vlinx.image.analyzer.ir1.analysis.DeadValueElimination
import io.vlinx.image.analyzer.ir1.analysis.CopyConstPropagation
import io.vlinx.image.analyzer.ir2.analysis.IR2Analyzer
import io.vlinx.image.analyzer.ir2.analysis.IR2Method
import io.vlinx.image.analyzer.meta.NativeImageMetadata
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer
import io.vlinx.image.analyzer.transform.PatternTransformer
import io.vlinx.logging.Logger


/**
 * 核心分析器 - 统一的分析管线入口
 *
 * 分析管线: Binary → Disasm → IR0(CFG+DataFlow) → IR1(Java语义) → Pattern Transform → Java Code
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class NativeImageAnalyzer(val filePath: String) {

    lateinit var binaryFile: BinaryFile
    var metadata: NativeImageMetadata? = null
    var disableLookup = false
    private var typeHierarchyCache: Map<String, TypeHierarchyAnalyzer.TypeInfo>? = null

    /**
     * 初始化：解析二进制文件，提取元数据
     */
    fun init() {
        Logger.INFO("NativeImageAnalyzer ${App.VERSION}")
        Logger.INFO("Loading binary file: $filePath")

        ClassInstanceInfo.resetCounters()
        binaryFile = detectArchAndCreateBinaryFile(filePath)

        // 尝试解析NativeImage内嵌的方法元数据
        try {
            metadata = NativeImageMetadata(binaryFile)
            metadata!!.parse()
            val methodCount = metadata!!.getMethodCount()
            if (methodCount > 0) {
                Logger.INFO("Parsed $methodCount method entries from NativeImage metadata")
            }
        } catch (t: Throwable) {
            Logger.WARN("Could not parse NativeImage metadata: ${t.message}")
        }
    }

    /**
     * 分析Java main方法 - 从入口开始完整分析
     */
    fun analyzeMain(): AnalysisResult {
        val methodAddr = binaryFile.getJavaMainAddr()
        Logger.INFO("Found Java main at 0x${methodAddr.toString(16)}")

        val method = binaryFile.getMethod(methodAddr, false)
            ?: throw AnalyzerException("Cannot read method at 0x${methodAddr.toString(16)}")
        method.javaMain = true
        applyMethodIdentity(method, methodAddr)
        prepareMainInitialization(method)
        prepareNativeCallees(method)

        return analyzeMethod(method)
    }

    /** A call's primitive ABI must be available before interpreting its caller,
     * including single-main mode. Only directly referenced application siblings
     * are prepared; bootstrap methods retain their independent ABI proof path. */
    private fun prepareNativeCallees(caller: Method) {
        val mapping = binaryFile.svmMapping()
        val owner = mapping.getMethodInfo(caller.addr)?.className ?: return
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(caller) ?: return
        flow.instructions.values.filter { it.op == "call" }.mapNotNull {
            io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(it.args.first())
        }.distinct().forEach { target ->
            val info = mapping.getMethodInfo(target) ?: return@forEach
            if (info.className != owner || info.methodName in setOf("main", "<init>", "<clinit>")) return@forEach
            val callee = binaryFile.getMethod(target, false) ?: return@forEach
            applyMethodIdentity(callee, target)
            prepareEntryParameters(callee)
        }
    }

    private fun prepareMainInitialization(main: Method) {
        val owner = binaryFile.svmMapping().getMethodInfo(main.addr)?.className ?: return
        val candidates = binaryFile.svmMapping().getMappedMethods().values.filter { it.className == owner && it.methodName == "<clinit>" }
        val address = candidates.singleOrNull()?.address ?: return
        val initializer = binaryFile.getMethod(address, false) ?: return
        val summary = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.summarize(initializer, main) ?: return
        applyMethodIdentity(initializer, address)
        val result = analyzeMethod(initializer)
        val body = result.javaCode.substringAfter('{', "").substringBeforeLast('}', "").trim()
        val lines = body.lines().map { it.trim() }.filter { it.isNotEmpty() && it != "return;" }
        // Only complete literal-output initializers are currently supported. Do not
        // attach a partially recovered initializer or invent missing side effects.
        val literalPrint = Regex("""System\.(out|err)\.println\("(?:[^"\\]|\\.)*"\);""")
        if (lines.isEmpty() || lines.any { !literalPrint.matches(it) }) return
        val native = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(initializer) ?: return
        val prints = native.instructions.values.filter { it.op == "call" &&
            io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(it.args.first())?.let { target ->
                binaryFile.svmMapping().getMethodName(target)?.substringBefore('(')
            } in setOf("java.io.PrintStream.println", "java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln") }
        // The summarized operations are Java println calls. Their internal exception
        // cleanup may bypass implWriteln (for example an interrupted lock acquire);
        // Java's println supplies that behavior itself. Order the operations on
        // normal edges, while the static-field proof above includes exception edges.
        val normal = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.create(native.instructions.values.toList(),
            terminatingCalls = native.terminatingCalls) ?: return
        if (prints.size != lines.size || !io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.orderedOnce(normal, prints.map { it.address })) return
        main.initializedHeapReferences = summary.references
        io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(main)?.let {
            main.initializedReferenceBranches = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.nonNullBranches(it, summary.references)
        }
        main.classInitializationPrefix = "static {\n" + lines.joinToString("\n") { "    $it" } + "\n}\n\n"
        Logger.INFO("  Runtime class initializer recovered for $owner (${summary.references.size} static references)")
    }

    /**
     * 分析指定地址的方法
     */
    fun analyzeMethodAt(addr: Long): AnalysisResult {
        val method = binaryFile.getMethod(addr, false)
            ?: throw AnalyzerException("Cannot read method at 0x${addr.toString(16)}")

        applyMethodIdentity(method, addr)
        prepareEntryParameters(method)

        return analyzeMethod(method)
    }

    /**
     * 分析指定地址的方法（带 SVM 方法信息）
     * 供 ProgramAnalyzer 批量分析时调用
     */
    fun analyzeMethodByInfo(addr: Long, svmInfo: SVMMethodMapping.MethodInfo): AnalysisResult {
        val isJavaMain = svmInfo.methodName == "main" && !svmInfo.className.startsWith("com.oracle.svm.") &&
            !svmInfo.className.startsWith("org.graalvm.")
        if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled()) {
            val cached = io.vlinx.image.analyzer.core.CoreProgram.cachedEmission(binaryFile, addr)
            if (cached != null) {
                val coreMethod = binaryFile.getCoreMethod(addr, svmInfo.qualifiedName)
                coreMethod.name = svmInfo.qualifiedName
                if (isJavaMain) {
                    coreMethod.javaMain = true
                    prepareMainInitialization(coreMethod)
                }
                if (coreMethod.classInitializationPrefix.isEmpty()) {
                    Logger.INFO("  core pipeline emitted ${coreMethod.name}")
                    return AnalysisResult(method = coreMethod, javaCode = cached, ir2Model = IR2Method(coreMethod.name, null, emptyList()), fromCore = true)
                }
            }
        }
        val method = binaryFile.getMethod(addr, false)
            ?: throw AnalyzerException("Cannot read method at 0x${addr.toString(16)}")

        method.name = svmInfo.qualifiedName
        if (isJavaMain) {
            method.javaMain = true
            prepareMainInitialization(method)
            prepareNativeCallees(method)
        }
        prepareEntryParameters(method)
        return analyzeMethod(method)
    }

    internal fun prepareEntryParameters(method: Method) {
        if (method.javaMain || method.explicitNativeParameters || method.entryParameterTypes.isNotEmpty() ||
            method.binaryFile !is Amd64BinaryFile) return
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        val allocations = io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes.forFlow(method.binaryFile, flow)
        val allocationLengths = allocations.arrayLengthCalls()
        if (allocationLengths.isNotEmpty()) {
            allocations.returnedType()?.takeIf { it.startsWith("[") }?.let {
                method.nativeReturnType = io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(it)
            }
        }
        val candidateInteger = io.vlinx.image.analyzer.ir1.analysis.NativeIntegerParameters.discover(flow)
        val integer = if (candidateInteger != null) {
            val full = method.binaryFile.getMethod(method.addr, false) ?: method
            full.analyzeWithoutCall()
            if (io.vlinx.image.analyzer.ir1.analysis.NativeIntegerParameters.supportsLocations(
                    full.parameters.map { it.location.toString() })) candidateInteger else null
        } else null
        val calls = if (integer == null) flow.instructions.values.filter { it.op == "call" }.mapNotNull { insn ->
            val target = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(insn.args.first()) ?: return@mapNotNull null
            io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile, target)?.let { insn.address to it.arguments }
        }.toMap() + allocationLengths else emptyMap()
        val integralEntries = io.vlinx.image.analyzer.ir1.analysis.NativeIntegralConsumers.infer(flow, calls)?.toMutableMap() ?: return
        for (selection in io.vlinx.image.analyzer.ir1.analysis.NativeBooleanString.outputs(method, flow).values) {
            if (integralEntries.putIfAbsent(selection.input, "int")?.let { it != "int" } == true) return
        }
        val types = integer ?: io.vlinx.image.analyzer.ir1.analysis.NativeFloatingParameters.discover(flow, calls, integralEntries)
            ?: if (metadata?.getMethodInfo(method.addr)?.returnType?.let { it.isNotBlank() && it != "void" } != true &&
                io.vlinx.image.analyzer.ir1.analysis.NativeNoParameters.prove(method, flow)) emptyMap() else return
        method.entryParameterTypes = types
        // All surviving native arguments are explicit primitives. Emit a static
        // lowering, including for an optimized-away Java receiver; no implicit
        // receiver or original descriptor is claimed by this signature.
        method.explicitNativeParameters = true
    }

    private fun applyMethodIdentity(method: Method, addr: Long) {
        metadata?.getMethodInfo(addr)?.let { info ->
            method.name = info.name
        }

        try {
            binaryFile.initSvmMapping()
            binaryFile.svmMapping().getMethodInfo(addr)?.let { svmInfo ->
                method.name = svmInfo.qualifiedName
                if (svmInfo.methodName == "main" && !svmInfo.className.startsWith("com.oracle.svm.")
                    && !svmInfo.className.startsWith("org.graalvm.")) {
                    method.javaMain = true
                }
            }
        } catch (_: Throwable) {
        }
    }

    private val preparingRunnableMethods = HashSet<Long>()

    private fun prepareRunnableTasks(method: Method) {
        if (binaryFile !is Amd64BinaryFile || !preparingRunnableMethods.add(method.addr)) return
        try {
            method.nativeThreadStatements.clear()
            for (task in io.vlinx.image.analyzer.ir1.analysis.NativeThreadObjects.discover(method)) {
                if (task.run in preparingRunnableMethods) continue
                val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(binaryFile, task.run) ?: continue
                if (!io.vlinx.image.analyzer.ir1.analysis.NativeEntryUnused.prove(flow, "rdi")) continue
                val result = analyzeMethodAt(task.run)
                // Embed the actually analyzed run body. Captured receivers,
                // parameterized lowerings, and imports need separate bindings.
                val signature = result.javaCode.substringBefore('{')
                if (signature.contains("import ") || !Regex("\\bvoid run\\(\\)\\s*$").containsMatchIn(signature)) continue
                val body = result.javaCode.substringAfter('{').substringBeforeLast('}').trim()
                val variable = "nativeThread${task.constructor.toString(16)}"
                method.nativeThreadStatements[task.constructor] = io.vlinx.image.analyzer.codegen.NativeRunnableSource.constructor(
                    variable, body, method.nativeRunnableAsAnonymous)
                for ((at, operation) in task.operations) method.nativeThreadStatements[at] = "$variable.$operation;"
                Logger.INFO("  Runnable image 0x${task.image.toString(16)} bound to actual run at 0x${task.run.toString(16)}")
            }
        } finally {
            preparingRunnableMethods.remove(method.addr)
        }
    }

    /**
     * 核心分析流程
     */
    internal fun analyzeMethod(method: Method): AnalysisResult {
        Logger.INFO("Analyzing method: ${method.name} at 0x${method.addr.toString(16)}")
        io.vlinx.image.analyzer.core.CoreDebug.report(method)

        // 新核心流水线先跑：完整建模了这个方法就直接用它的输出，旧流水线(含 IR0)不再执行；
        // 否则退回旧流水线(日志里记退回原因)。旧流水线的 IR0 在大方法上可能耗尽内存或超时，所以排在后面。
        if (io.vlinx.image.analyzer.core.CoreProgram.isEnabled() && method.classInitializationPrefix.isEmpty()) {
            val coreCode = io.vlinx.image.analyzer.core.TargetAbi.withAbi(io.vlinx.image.analyzer.core.TargetAbi.of(binaryFile)) {
                io.vlinx.image.analyzer.core.CoreProgram.cachedEmission(binaryFile, method.addr)
                    ?: io.vlinx.image.analyzer.core.CorePipeline(method).emit()
            }
            if (coreCode != null) {
                Logger.INFO("  core pipeline emitted ${method.name}")
                return AnalysisResult(method = method, javaCode = coreCode, ir2Model = IR2Method(method.name, null, emptyList()), fromCore = true)
            }
        }

        prepareRunnableTasks(method)

        // Phase 1: IR0 分析 (CFG构建 + 数据流分析)
        Logger.INFO("  Phase 1: IR0 analysis (CFG + dataflow)...")
        val options = AnalysisOptions()
        if (disableLookup) {
            options.lookupMethodName = false
        }
        method.analyze(options)
        io.vlinx.image.analyzer.ir1.analysis.NativeArrayReturns.rewrite(method)


        // Phase 2: IR1 分析 (Java语义提升)
        Logger.INFO("  Phase 2: IR1 analysis (Java semantic lifting)...")
        val ir1Analyzer = IR1Analyzer(method)
        try {
            ir1Analyzer.analyze()
        } catch (t: Throwable) {
            Logger.ERROR("  IR1 analysis error (non-fatal): ${t.message}")
        }

        // Phase 3: 模式变换 (字符串拼接/new对象/边界检查 等模式识别)
        Logger.INFO("  Phase 3: Pattern transformation...")
        val transformer = PatternTransformer(method, metadata)
        transformer.transform()

        io.vlinx.image.analyzer.ir1.analysis.NativeMemorySnapshots.rewrite(method)

        // Phase 3.5: 寄存器活跃区间拆分
        // 同一个寄存器在一个方法里会先后装完全不同的值, 代码生成拿寄存器名当变量名,
        // 两个互不相干的值就被并成一个变量。这里按定义点把它们拆成不同的变量。
        Logger.INFO("  Phase 3.5: Register live-range splitting...")
        try {
            val splitter = RegisterLiveRangeSplitter(method)
            val splits = splitter.run(SPLIT_REGISTER_LIVE_RANGES, SPLIT_STACK_SLOT_LIVE_RANGES)
            Logger.INFO(
                "    splittable registers: ${splits.size}"
                        + " (registers: ${if (SPLIT_REGISTER_LIVE_RANGES) "applied" else "analysis only"},"
                        + " stack slots: ${if (SPLIT_STACK_SLOT_LIVE_RANGES) "applied" else "analysis only"})"
            )
            for (split in splits) {
                Logger.INFO("    ${split.register}: ${splitter.describe(split)}")
            }
        } catch (t: Throwable) {
            Logger.ERROR("  Register split error (non-fatal): ${t.message}")
        }

        io.vlinx.image.analyzer.ir1.analysis.NativeVarargsAnalysis(method).rewrite()

        // Phase 3.6: 变量表。拆分之后每个存储位置名在整个方法里只表示一个值，
        // 在这里给它们一次定好名字和类型，代码生成只查表。
        try {
            val table = VariableTable.build(method)
            method.variableTable = table
            table.log()
        } catch (t: Throwable) {
            Logger.ERROR("  Variable table error (non-fatal): ${t.message}")
        }

        // Phase 3.8（先于 3.7 跑）: 拷贝与常量传播。一处读取只有一个到达定义、那个定义是常量或
        // 没被改过的拷贝，就换成右边；换完的拷贝由下面的死值消除收掉。
        Logger.INFO("  Phase 3.8: Copy/constant propagation...")
        try {
            CopyConstPropagation(method).run()
        } catch (t: Throwable) {
            Logger.ERROR("  Copy/constant propagation error (non-fatal): ${t.message}")
        }

        // Phase 3.7: 死值消除。拼接识别吃掉 getChars 之后，喂给它的位数阶梯就没人读了，
        // 按数据流标成 removable。不看内联栈。
        Logger.INFO("  Phase 3.7: Dead value elimination...")
        try {
            DeadValueElimination(method).run()
        } catch (t: Throwable) {
            Logger.ERROR("  Dead value elimination error (non-fatal): ${t.message}")
        }

        // Phase 4: IR2 语义结构恢复
        Logger.INFO("  Phase 4: IR2 semantic structuring...")
        val ir2 = try {
            IR2Analyzer(method, binaryFile, getTypeHierarchy()).analyze()
        } catch (t: Throwable) {
            Logger.ERROR("  IR2 analysis error (non-fatal): ${t.message}")
            IR2Analyzer(method, binaryFile).analyze()
        }

        // Phase 5: Java代码生成
        Logger.INFO("  Phase 5: Java code generation...")
        val codeGen = JavaCodeGenerator(method, metadata, ir2, getTypeHierarchy())
        val generated = codeGen.generate()
        val javaCode = if (method.classInitializationPrefix.isEmpty()) generated else {
            val imports = generated.lines().filter { it.startsWith("import ") }
            val body = generated.lines().filterNot { it.startsWith("import ") }.joinToString("\n")
            (imports.joinToString("\n").takeIf { it.isNotEmpty() }?.plus("\n\n") ?: "") + method.classInitializationPrefix + body
        }

        return AnalysisResult(
            method = method,
            javaCode = javaCode,
            ir2Model = ir2
        )
    }

    private fun getTypeHierarchy(): Map<String, TypeHierarchyAnalyzer.TypeInfo> {
        typeHierarchyCache?.let { return it }
        val hierarchy = try {
            TypeHierarchyAnalyzer(binaryFile).analyze()
        } catch (t: Throwable) {
            Logger.WARN("Type hierarchy analysis unavailable in single-method pipeline: ${t.message}")
            emptyMap()
        }
        typeHierarchyCache = hierarchy
        return hierarchy
    }

    class AnalyzerException(message: String) : Exception(message)

    companion object {

        /** 寄存器活跃区间拆分是否真正改写 IR1。false 时只做分析与日志。 */
        const val SPLIT_REGISTER_LIVE_RANGES = true

        /** 栈槽活跃区间拆分是否真正改写 IR1。 */
        const val SPLIT_STACK_SLOT_LIVE_RANGES = true

        /**
         * 检测二进制文件的架构并创建对应的 BinaryFile
         *
         * ELF: e_machine 字段 (偏移 0x12, 2字节)
         *   - 0x3E (62) = x86_64
         *   - 0xB7 (183) = AArch64
         *
         * Mach-O: cputype 字段 (偏移 0x04, 4字节)
         *   - 0x01000007 = x86_64
         *   - 0x0100000C = ARM64
         *
         * PE: Machine 字段 (在 PE header 中)
         *   - 0x8664 = x86_64
         *   - 0xAA64 = ARM64
         */
        fun detectArchAndCreateBinaryFile(filePath: String): BinaryFile {
            val file = java.io.RandomAccessFile(filePath, "r")
            val magic = ByteArray(4)
            file.read(magic)

            val arch = try {
                when {
                    // ELF: 0x7f 'E' 'L' 'F'
                    magic[0] == 0x7f.toByte() && magic[1] == 'E'.code.toByte()
                            && magic[2] == 'L'.code.toByte() && magic[3] == 'F'.code.toByte() -> {
                        file.seek(0x12)
                        val machine = file.readUnsignedShort().let {
                            // ELF 是小端序
                            val b = ByteArray(2)
                            file.seek(0x12)
                            file.read(b)
                            (b[1].toInt() and 0xFF shl 8) or (b[0].toInt() and 0xFF)
                        }
                        when (machine) {
                            0x3E -> "amd64"     // EM_X86_64
                            0xB7 -> "aarch64"   // EM_AARCH64
                            else -> "amd64"
                        }
                    }

                    // Mach-O 64-bit: 0xFEEDFACF (little-endian) or 0xCFFAEDFE (big-endian)
                    magic[0] == 0xCF.toByte() && magic[1] == 0xFA.toByte()
                            && magic[2] == 0xED.toByte() && magic[3] == 0xFE.toByte() -> {
                        // Little-endian Mach-O 64-bit
                        file.seek(4)
                        val b = ByteArray(4)
                        file.read(b)
                        val cputype = (b[3].toInt() and 0xFF shl 24) or
                                (b[2].toInt() and 0xFF shl 16) or
                                (b[1].toInt() and 0xFF shl 8) or
                                (b[0].toInt() and 0xFF)
                        when (cputype) {
                            0x01000007 -> "amd64"   // CPU_TYPE_X86_64
                            0x0100000C -> "aarch64"  // CPU_TYPE_ARM64
                            else -> "amd64"
                        }
                    }

                    magic[0] == 0xFE.toByte() && magic[1] == 0xED.toByte()
                            && magic[2] == 0xFA.toByte() && magic[3] == 0xCF.toByte() -> {
                        // Big-endian Mach-O 64-bit
                        file.seek(4)
                        val b = ByteArray(4)
                        file.read(b)
                        val cputype = (b[0].toInt() and 0xFF shl 24) or
                                (b[1].toInt() and 0xFF shl 16) or
                                (b[2].toInt() and 0xFF shl 8) or
                                (b[3].toInt() and 0xFF)
                        when (cputype) {
                            0x01000007 -> "amd64"
                            0x0100000C -> "aarch64"
                            else -> "amd64"
                        }
                    }

                    // PE: 'M' 'Z'
                    magic[0] == 'M'.code.toByte() && magic[1] == 'Z'.code.toByte() -> {
                        // 读取 PE header offset (偏移 0x3C)
                        file.seek(0x3C)
                        val peOffsetBytes = ByteArray(4)
                        file.read(peOffsetBytes)
                        val peOffset = (peOffsetBytes[3].toInt() and 0xFF shl 24) or
                                (peOffsetBytes[2].toInt() and 0xFF shl 16) or
                                (peOffsetBytes[1].toInt() and 0xFF shl 8) or
                                (peOffsetBytes[0].toInt() and 0xFF)
                        // Machine field is at PE offset + 4
                        file.seek(peOffset.toLong() + 4)
                        val machineBytes = ByteArray(2)
                        file.read(machineBytes)
                        val machine = (machineBytes[1].toInt() and 0xFF shl 8) or
                                (machineBytes[0].toInt() and 0xFF)
                        when (machine) {
                            0x8664 -> "amd64"
                            0xAA64 -> "aarch64"
                            else -> "amd64"
                        }
                    }

                    else -> "amd64"
                }
            } finally {
                file.close()
            }

            Logger.INFO("Detected architecture: $arch")
            return when (arch) {
                "aarch64" -> Aarch64BinaryFile(filePath)
                else -> Amd64BinaryFile(filePath)
            }
        }
    }
}

/**
 * 分析结果
 * IR0/IR1 惰性计算: 仅在访问时生成 (避免复杂CFG的IR dump无限递归问题)
 */
class AnalysisResult(
    val method: Method,
    val javaCode: String,
    val ir2Model: IR2Method,
    /** 新核心流水线的输出：旧流水线(IR0 及之后)没有跑 */
    val fromCore: Boolean = false
) {
    val ir0: String by lazy { method.getIR0(false, false) }
    val ir0Brief: String by lazy { method.getIR0(true, false) }
    val ir1: String by lazy { method.getIR1(false) }
    val ir1Brief: String by lazy { method.getIR1(true) }
    val ir2: String by lazy { ir2Model.render(false) }
    val ir2Brief: String by lazy { ir2Model.render(true) }
}
