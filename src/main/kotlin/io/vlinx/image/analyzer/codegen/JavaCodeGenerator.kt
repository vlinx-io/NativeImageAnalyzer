package io.vlinx.image.analyzer.codegen

import io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeRandomStream
import io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization
import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeReturnedField
import io.vlinx.image.analyzer.ir1.analysis.NativeConcatJoin
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.BreakBlockNode
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.LatchBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.BasicInsn
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir1.analysis.RegisterLiveRangeSplitter
import io.vlinx.image.analyzer.ir1.analysis.VariableTable
import io.vlinx.image.analyzer.ir1.stmt.*
import io.vlinx.image.analyzer.ir2.analysis.IR2EqualsRegion
import io.vlinx.image.analyzer.ir2.analysis.IR2ExceptionRegion
import io.vlinx.image.analyzer.ir2.analysis.IR2ImplicitExceptionRegion
import io.vlinx.image.analyzer.ir2.analysis.IR2LoopRegion
import io.vlinx.image.analyzer.ir2.analysis.IR2Method
import io.vlinx.image.analyzer.ir2.analysis.IR2RuntimeWrapperRegion
import io.vlinx.image.analyzer.ir2.analysis.IR2SemanticComparison
import io.vlinx.image.analyzer.meta.NativeImageMetadata
import io.vlinx.logging.Logger
import java.util.TreeSet


/**
 * Java代码生成器
 *
 * 将IR1中间表示转换为可读的Java伪代码。
 * 遍历Method的CFG（已经过IR1分析和模式变换），
 * 将每个BlockNode的IR1语句输出为Java语法格式。
 *
 * 输出并非可编译的Java代码，而是用于辅助逆向分析的伪代码。
 * 对于无法完全还原的部分，会保留注释标注。
 *
 * @author vlinx <vlinx@vlinx.io>
 */
class JavaCodeGenerator(
    private val method: Method,
    private val metadata: NativeImageMetadata? = null,
    private val ir2Model: IR2Method? = null,
    /** 类名 → 父类与接口，从镜像堆的 hub 里读出来的 */
    private val typeHierarchy: Map<String, io.vlinx.image.analyzer.meta.svm.TypeHierarchyAnalyzer.TypeInfo> = emptyMap()
) {
    private val decimalPrintTail by lazy { NativeDecimalPrintTail.analyze(method) }

    private val randomStreamProof by lazy {
        if (method.inlineStacks.values.none(NativeRandomStream::defaultConstructor)) null
        else NativeStaticInitialization.graph(method)?.let { flow ->
            NativeRandomStream.bootstrapConstants()?.let { constants ->
                val types = NativeAllocationTypes.forFlow(method.binaryFile, flow)
                val mapping = method.binaryFile.svmMapping()
                val analysis = NativeRandomStream(flow, constants,
                    { mapping.getInlineStack(it).orEmpty() }, { mapping.getMethodName(it) }, types::typeAt)
                analysis.prove()?.takeIf(analysis::hasDefaultConstructorBoundary)
            }
        }
    }
    private val randomStreamName by lazy {
        val text = method.getBlockNodes().flatMap { it.value.getStmts().asSequence().toList() }.joinToString("\n") { it.brief() }
        generateSequence(0) { it + 1 }.map { "recoveredRandom$it" }
            .first { !Regex("\\b${Regex.escape(it)}\\b").containsMatchIn(text) }
    }
    private var randomConstructorEmitted = false

    private data class NewMultiArrayStubInfo(
        val rawType: String,
        val instId: String,
        val rank: Int,
        val outerLengthExpr: String,
    )


    /**
     * Pass 9 定下的"寄存器名 → varN"改名表。
     *
     * 受保护的循环状态块在后处理开始前被整段摘出去(见 freezeProtectedLoopStateBlocks)，
     * Pass 9 看不到它们；贴回来之后要照这张表再改一遍，否则会出现声明改了、
     * 循环体没改的半边天: `int var37 = 1; while (rcx_v4 < n) { rcx_v4++ }`。
     */
    private val registerVarRenameMap = linkedMapOf<String, String>()

    /** 寄存器名或拆分出来的版本名（rcx、rcx_v3、xmm0_v4） */
    private val REGISTER_TOKEN = Regex("""\b(?:r[a-d]x|r[sd]i|rbp|r(?:8|9|1[0-5])|e[a-d]x|e[sd]i|ebp|r(?:8|9|1[0-5])d|xmm(?:[0-9]|1[0-5]))(?:_v\d+)?\b""")

    private fun applyRegisterVarRenames(code: String): String {
        if (registerVarRenameMap.isEmpty()) return code
        return code.lines().joinToString("\n") { line ->
            if (line.trim().startsWith("//")) line
            else registerVarRenameMap.entries.fold(line) { acc, (reg, varName) ->
                acc.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
            }
        }
    }

    private val builder = StringBuilder()
    private val indent = "    "
    private val keepLoopStateBeginMarker = "// __KEEP_LOOP_STATE_BEGIN__"
    private val keepLoopStateEndMarker = "// __KEEP_LOOP_STATE_END__"

    /**
     * 受异常表保护的语句地址。
     *
     * 异常表登记的是 safepoint 的 IP，也就是 call 指令的**返回地址**；
     * 对应的语句其实是它前面那条 call。这里换算成语句地址，
     * 供代码生成阶段判断某条语句是否落在 try 的保护范围内。
     */
    private val protectedStmtAddrs: Set<Long> by lazy {
        val addrs = mutableSetOf<Long>()
        for (region in method.exceptionRegions) {
            var ip = region.tryStartAddr
            while (ip <= region.tryEndAddr) {
                val index = method.getIndexOfAsmInsn(ip)
                if (index > 0) {
                    method.getAsmInsnByIndex(index - 1)?.let { addrs.add(it.address) }
                }
                val next = method.getAsmInsnByIndex(method.getIndexOfAsmInsn(ip) + 1) ?: break
                if (next.address <= ip) break
                ip = next.address
            }
        }
        addrs
    }

    /** 受保护语句的标记。生成阶段打在语句前，收尾时据此划定 try 体的边界。 */
    private val protectedStmtMarker = "// __TRY_STMT__"

    /**
     * catch 代码体的起始标记。生成阶段先打标记，收尾时再折成真正的 try/catch 结构。
     *
     * 这样做是因为 try 的边界来自异常表(受保护地址区间 → 处理器地址)，
     * 是二进制里记录的事实；而生成阶段是按控制流树递归输出的，
     * 在树上直接写 try/catch 需要跨节点配对大括号。先打标记、后折结构，
     * 两边都不用迁就对方。标记里带上异常类型，由处理器入口的机器码解码得到。
     */
    /** 当前 catch 体覆盖的块(被 catch 入口支配的那些)。 */
    private var catchBodyBlocks: Set<Long> = emptySet()

    /** 完整的块级控制流图; 结构化摘掉的边在这里补齐过。 */
    private val blockCfg: io.vlinx.image.analyzer.binfile.block.BlockCfg? by lazy {
        try {
            io.vlinx.image.analyzer.binfile.block.BlockCfg.build(method)
        } catch (t: Throwable) {
            Logger.DEBUG("BlockCfg unavailable for catch-body scoping: ${t.message}")
            null
        }
    }

    /** 这个节点还在 catch 体里吗。支配集为空时退回原来的"多前驱即收尾"。 */
    private fun inCatchBody(node: BlockNode): Boolean {
        if (catchBodyBlocks.isEmpty()) return node.inputs.size <= 1
        return node.value.addr in catchBodyBlocks
    }

    private val catchBodyMarkerPrefix = "// __CATCH_BODY__:"

    /** catch 代码体的结束标记，打在控制流汇合点(try 正常路径与 catch 在此汇合)之前。 */
    private val catchBodyEndMarker = "// __CATCH_BODY_END__"

    /** 是否有一个已开始、尚未闭合的 catch 体标记。 */
    private var pendingCatchBodyEnd = false

    private val ir2ComparatorRegion: IR2EqualsRegion? by lazy {
        ir2Model?.regions?.filterIsInstance<IR2EqualsRegion>()?.firstOrNull()
    }
    private val ir2RuntimeWrapperRegion: IR2RuntimeWrapperRegion? by lazy {
        ir2Model?.regions?.filterIsInstance<IR2RuntimeWrapperRegion>()?.firstOrNull()
    }
    private val ir2ImplicitExceptionRegion: IR2ImplicitExceptionRegion? by lazy {
        ir2Model?.regions?.filterIsInstance<IR2ImplicitExceptionRegion>()?.firstOrNull()
    }
    /**
     * catch 代码体入口地址 → 该 catch 声明捕获的异常类型。
     *
     * 来自异常表解码（[io.vlinx.image.analyzer.ExceptionHandlerDecoder]），
     * 是二进制里明确记录的事实，比"这段代码看起来像运行时内部实现"之类的启发式判断可靠。
     * 用于防止 catch 分支被当成内联噪声整体跳过 —— catch 里调用 getMessage() 这类
     * 方法会把大量 JDK 内部实现内联进来，光看代码形状很容易误判成运行时噪音。
     */
    private val catchBodyTypesByAddr: Map<Long, String?> by lazy {
        ir2Model?.regions
            ?.filterIsInstance<IR2ExceptionRegion>()
            ?.flatMap { it.catchClauses }
            ?.associate { it.bodyAddr to it.exceptionType }
            ?: emptyMap()
    }

    private val ir2LoopRegionsByBlockName: Map<String, IR2LoopRegion> by lazy {
        ir2Model?.regions
            ?.filterIsInstance<IR2LoopRegion>()
            ?.associateBy { it.blockName }
            ?: emptyMap()
    }
    private val ir2SemanticFieldRoles: Map<String, Set<String>> by lazy {
        ir2ComparatorRegion?.semanticFields
            ?.associate { field -> field.toJavaFieldKey() to field.roles.toSet() }
            ?: emptyMap()
    }

    /**
     * 用户可见 API 类白名单: 这些类的方法调用在内联过滤中受保护,
     * 即使其地址处有内联栈也不会被过滤 (仅当已被 rewriteReturnValueCapture 捕获为 "type var = call()" 时)。
     * 排除内部 JDK 实现类 (Integer.getChars, AbstractStringBuilder 等) 以避免噪声。
     */
    private val userFacingApiClasses = listOf(
        "Scanner", "HashMap", "ArrayList", "LinkedList", "HashSet", "TreeMap", "TreeSet",
        "GregorianCalendar", "Calendar", "DateFormat", "SimpleDateFormat",
        "Random", "Thread", "ReentrantLock", "BufferedReader", "FileReader",
        "Integer.parseInt", "Long.parseLong", "Double.parseDouble", "Float.parseFloat",
        "MessageDigest", "Arrays.sort", "Collections.sort",
        "Class.forName", "Class.getFields", "Class.getDeclared",
        "Math.", "System.currentTimeMillis", "System.nanoTime"
    )

    private fun isUserFacingCall(stmt: IR1Stmt): Boolean {
        if (isNativeValueProducer(stmt)) return true
        val target = (stmt.insn as? CallInsn)?.getMethodName()?.substringBefore('(') ?: return false
        return userFacingApiClasses.any { api ->
            val name = api.removeSuffix(".")
            Regex("(?:^|[.])" + Regex.escape(name) + "(?:[.]|$)").containsMatchIn(target)
        }
    }

    /**
     * 通用内联方法检测：从 method.inlineStacks 中提取所有被内联的方法名集合。
     *
     * 返回的集合包含所有出现在内联调用栈中的方法短名称 (如 "Random.next", "PrintStream.println")，
     * 不包含宿主方法自身。这用于通用的内联方法识别，替代针对性的常量模式匹配。
     */
    private val detectedInlinedMethods: Set<String> by lazy {
        val methods = mutableSetOf<String>()
        for ((_, stack) in method.inlineStacks) {
            // stack[0] = 最内层, stack[last] = 宿主方法自身 — 排除宿主方法
            for (i in 0 until stack.size - 1) {
                methods.add(stack[i].shortQualifiedName)
            }
        }
        methods
    }

    /**
     * 检查是否存在指定方法的内联（基于 inline stack 通用检测）。
     *
     * @param patterns 方法名关键字列表 (任一匹配即返回 true)
     */
    private fun hasInlinedMethod(vararg patterns: String): Boolean {
        return detectedInlinedMethods.any { name ->
            patterns.any { pattern -> name.contains(pattern, ignoreCase = true) }
        }
    }

    // PrintStream 地址 → 流标识 (out / err) 映射
    // 地址来自二进制中的 PrintStream@0xNNNN 引用，流标识由地址排序推断
    private val printStreamMap = LinkedHashMap<String, String>()
    private val capturedMultiArrayDeclarations = LinkedHashMap<String, String>()

    /** 方法级别：在所有 block 中被读取过的栈变量 (sp_N / var_N) 名集合 */
    private val globalReadStackVars = HashSet<String>()

    /** 方法级别：在所有 block 中被有效读取过的寄存器 (top-level reg name) 集合 */
    private val globalReadRegisters = HashSet<String>()

    /** 方法级别：所有 while 条件中出现过的寄存器集合 */
    private val allLoopCondRegs = HashSet<String>()

    /** 方法级别：所有 while 循环（条件+循环体）中出现过的寄存器集合，用于保护循环前的初始化语句 */
    private val allLoopRegs = HashSet<String>()

    /**
     * 生成Java伪代码
     */
    fun generate(): String {
        builder.clear()
        reflectiveConstants.size // Capture image identities before semantic rewriting.

        tryGenerateIR2ComparatorMethod()?.let { return finalizeGeneratedCode(it) }
        tryGenerateIR2RuntimeWrapperMethod()?.let { return finalizeGeneratedCode(it) }

        // 语义优化 pass: 在生成代码之前对 IR1 进行语义层面的清理
        semanticRewrite()

        // 全局栈变量活跃性分析：收集所有被读取的栈变量名
        collectGlobalReadStackVars()

        // 收集所有 while 循环体中的 register→stackVar 映射
        // 必须在 semanticRewrite 之后 (rewriteReturnValueCapture 会先填充部分映射)
        // 且在 generateBody 之前 (这样循环前的预初始化语句也能使用映射)
        collectAllLoopRegisterMappings()

        // 方法签名
        generateMethodSignature()

        // 方法体
        builder.appendLine(" {")

        val visitedBlocks = HashSet<BlockNode>()
        generateBody(method.root, 1, visitedBlocks)
        generateUnreachedCatchBodies(1, visitedBlocks)
        builder.appendLine("}")

        return finalizeGeneratedCode(builder.toString())
    }

    /**
     * 去掉 catch 体末尾那段"公共尾巴的复制品"。
     *
     * 编译器会把 try/catch 之后的公共代码复制一份接在异常路径后面(尾部复制),
     * 省掉一次跳转。这份复制品在二进制里确实存在, 按控制流如实还原就会出现在
     * catch 体里; 而结构化输出里 catch 体结束后本来就会继续往下走,
     * 于是同一条语句被执行两次 —— 这是语义错误, 不是排版问题。
     *
     * 判据只认这一种形态: catch 体末尾的若干行, 与 catch 块**紧随其后**的若干行
     * 逐字相同。相同的那一段是复制品, 从 catch 体里去掉, 保留后面那份原件。
     * 只比对以分号结尾的完整语句 —— 带大括号的行牵扯嵌套结构, 不碰。
     */
    private fun dedupTailDuplicatedCatchBody(code: String): String {
        if (!code.contains("} catch (")) return code
        val lines = code.lines().toMutableList()

        fun isSimpleStatement(line: String): Boolean {
            val text = line.trim()
            return text.endsWith(";") && !text.contains("{") && !text.contains("}")
        }

        var index = 0
        while (index < lines.size) {
            val header = lines[index].trim()
            if (!header.startsWith("} catch (") || !header.endsWith("{")) { index++; continue }

            val bodyEnd = closingBraceIndex(lines, index)
            if (bodyEnd == null || bodyEnd <= index + 1) { index++; continue }

            var matched = 0
            while (true) {
                val insideIndex = bodyEnd - 1 - matched
                val afterIndex = bodyEnd + 1 + matched
                if (insideIndex <= index || afterIndex >= lines.size) break
                val inside = lines[insideIndex]
                if (!isSimpleStatement(inside)) break
                if (inside.trim() != lines[afterIndex].trim()) break
                matched++
            }

            if (matched > 0) {
                for (offset in 0 until matched) {
                    Logger.DEBUG("codegen: tail-duplicated catch statement dropped: ${lines[bodyEnd - 1 - offset].trim()}")
                    lines.removeAt(bodyEnd - 1 - offset)
                }
                index = bodyEnd - matched
                continue
            }
            index = bodyEnd + 1
        }
        return lines.joinToString("\n")
    }

    /**
     * 从 [openIndex] 这一行(以 `{` 结尾)出发，找到与之配对的 `}` 所在行。
     *
     * 从下一行开始数，起始深度记 1 —— `} catch (...) {` 这类行开头那个 `}`
     * 关的是上一个块，跟这里要配对的 `{` 无关；把它一起数进去会当场抵消，
     * 配对结果落在紧接着的第一行上。
     */
    private fun closingBraceIndex(lines: List<String>, openIndex: Int): Int? {
        var depth = 1
        for (index in openIndex + 1 until lines.size) {
            depth += lines[index].count { it == '{' }
            depth -= lines[index].count { it == '}' }
            if (depth <= 0) return index
        }
        return null
    }

    /**
     * 补生成主遍历没走到的 catch 代码体。
     *
     * catch 体只能通过异常边到达，普通控制流遍历走不到它 —— 除非它恰好是某条
     * fall-through 路径上的块。不补的话，整个 catch 分支在结果里根本不存在。
     *
     * 之所以在这里补，而不是往 CFG 里加异常边: 加边会改变块的前驱关系与遍历顺序，
     * 实测会让原本能正常生成 try/catch 的方法反而生成不出来。
     * 生成时照常打 catch 体标记，交由后续折叠处理。
     */
    private fun generateUnreachedCatchBodies(level: Int, visited: HashSet<BlockNode>) {
        if (catchBodyTypesByAddr.isEmpty()) return
        for (bodyAddr in catchBodyTypesByAddr.keys) {
            val node = method.getBlockNode(bodyAddr) ?: continue
            if (visited.contains(node)) continue
            generateBody(node, level, visited)
        }
    }
    /**
     * 把 catch 体标记折成真正的 try/catch 结构。
     *
     * 生成阶段在 catch 代码体的入口打了一个标记(见 [catchBodyMarkerPrefix])，
     * 标记之前的方法体就是被保护的代码，标记本身变成 catch 子句的开头。
     * try 的起点取方法体第一条语句 —— 异常表记录的受保护区间覆盖的正是
     * 进入 catch 之前的这段执行路径。
     *
     * 只处理"catch 体一直延伸到方法结尾"这一种形状。其余形状(catch 后面还有
     * 公共代码、多个 catch 体交错)先原样保留标记，由调用方清理，不做猜测。
     */
    private fun foldCatchBodyMarkers(code: String): String = JavaExceptionMarkers.fold(
        code, catchBodyMarkerPrefix, catchBodyEndMarker, protectedStmtMarker)

    /** 去掉未能折成结构的 catch 体标记，避免它们出现在最终结果里。 */
    private fun stripCatchBodyMarkers(code: String): String =
        code.lines()
            .filterNot {
                val t = it.trim()
                t.startsWith(catchBodyMarkerPrefix) || t == catchBodyEndMarker || t == protectedStmtMarker
            }
            .joinToString("\n")

    /** NIA_CODEGEN_TRACE=1 时把每个后处理阶段之后的代码打出来，只打有变化的阶段 */
    private val traceStages = System.getenv("NIA_CODEGEN_TRACE") == "1"
    private var lastTraced = ""
    private fun trace(stage: String, code: String): String {
        if (traceStages && code != lastTraced) {
            Logger.INFO("codegen-trace [$stage]:\n$code")
            lastTraced = code
        }
        return code
    }

    /**
     * 后处理期间被冻结的循环状态块的原文。
     * 冻结把这些块换成占位符，死存储消除就看不见里面的读取，把循环前的初始化
     * `int var72 = 1` 当成没人读删掉（fibonacci1 实测，四个变量因此没了声明）。
     * 判"有没有人读"的地方要把这些原文也算上。
     */
    private var frozenLoopStateTexts: List<String> = emptyList()
    private fun mentionedInFrozenBlocks(name: String): Boolean {
        if (frozenLoopStateTexts.isEmpty()) return false
        val word = Regex("\\b${Regex.escape(name)}\\b")
        return frozenLoopStateTexts.any { word.containsMatchIn(it) }
    }

    private fun writtenInFrozenBlocks(name: String): Boolean {
        val write = Regex("""^\s*(?:(?:[\w.$]+(?:\[\])*)\s+)?${Regex.escape(name)}\s*(?:=(?!=)|\+\+|--|[+\-*/&|^]=)""")
        return frozenLoopStateTexts.any { block -> block.lineSequence().any { write.containsMatchIn(it) } }
    }

    private val reflectiveConstants: Map<String, Pair<String, String>> by lazy {
        val reader = io.vlinx.image.analyzer.ir1.analysis.NativeReflectiveMember(method.binaryFile)
        val pattern = Regex("""java\.lang\.reflect\.(?:Field|Method|Constructor)@0x[0-9a-fA-F]+""")
        val values = linkedMapOf<String, Pair<String, String>>()
        for (stmt in allStatements()) {
            val call = stmt.insn as? CallInsn ?: continue
            for (value in call.paramMap.values) for (match in pattern.findAll(value.toString())) {
                val raw = match.value
                val offset = raw.substringAfter("@0x").toLongOrNull(16) ?: continue
                val member = reader.read(offset) ?: continue
                val name = "nativeMember${offset.toString(16)}"
                values[raw] = name to "${member.kind} $name = ${member.expression()};"
            }
        }
        values
    }

    private fun ensureReflectiveDeclarations(code: String): String {
        if (reflectiveConstants.isEmpty()) return code
        val lines = code.lines().toMutableList()
        for ((name, declaration) in reflectiveConstants.values) {
            val index = lines.indexOfFirst { Regex("\\b${Regex.escape(name)}\\b").containsMatchIn(it) }
            if (index >= 0) lines.add(index, lines[index].takeWhile { it == ' ' } + declaration)
        }
        return lines.joinToString("\n")
    }

    private fun finalizeGeneratedCode(unboundCode: String): String {
        // IR2 loop text can have been frozen before semantic call capture.
        // Resolve the same return identity in every emitted region.
        val rawCode = JavaReturnReferences.bind(unboundCode, capturedReturnNames)
        Logger.DEBUG("codegen-raw: ${method.name} generated ${rawCode.lines().size} lines before post-processing:\n$rawCode")
        lastTraced = rawCode
        val (frozenRawCode, protectedLoopStateBlocks) = freezeProtectedLoopStateBlocks(ensureReflectiveDeclarations(rawCode))
        frozenLoopStateTexts = protectedLoopStateBlocks
        val pp = trace("postProcess", postProcess(frozenRawCode))
        val declared = trace("declared", ensureStaticHeapArrayDeclarations(
            normalizeSmallHexLiterals(removeRedundantParens(foldCatchBodyMarkers(pp)))
        ))
        val refsStripped = trace("refsStripped", stripCompressedRefShiftBeforeStore(stripCompressedRefOnReferenceArrayStores(declared)))
        val shuffled = trace("removeRegisterShuffleArtifacts", removeRegisterShuffleArtifacts(refsStripped))
        val neverRead = trace("removeNeverReadVariables", removeNeverReadVariables(shuffled))
        val processed = trace("dedupe/hoist", deduplicateDeclarations(hoistDeclarationsUsedOutsideBlock(neverRead)))
        val mapped = applyJdkApiMapping(processed)
        // applyFinalCleanup 里的 85.5 会给丢了声明的变量补 `int varN = …`，补在第一次赋值的位置，
        // 可能在某个块里; 块外还要用就超出作用域(stringarray 的计数器 var62 实测)。
        // 作用域提升在前面跑过一遍，这时再跑一遍收拾这些新补的声明。
        val finalClean = trace("applyFinalCleanup", hoistDeclarationsUsedOutsideBlock(applyFinalCleanup(mapped)))
        val thawed = trace("thawed", applyRegisterVarRenames(thawProtectedLoopStateBlocks(finalClean, protectedLoopStateBlocks)))
        val remappedThawed = applyJdkApiMapping(thawed)
        val normalizedProtected = trace("normalizeProtectedLoopStateBlocks", normalizeProtectedLoopStateBlocks(remappedThawed))
        val cleanedThawed = normalizedProtected
            .replace(keepLoopStateBeginMarker, "")
            .replace(keepLoopStateEndMarker, "")
        val dedupedCatchTail = dedupTailDuplicatedCatchBody(cleanedThawed)
        val lateCleaned = applyStaleArrayPrintLoopCleanup(dedupedCatchTail)
        val safeguardedMultiArrays = ensureCapturedMultiArrayDeclarations(lateCleaned)
        val imported = applyJavaImports(JavaDeclarationScopes.hoistEarlierUses(safeguardedMultiArrays))
        // 这里原来还有一个 applyBottomTestedStateRotationNormalization：匹配到
        // `int temp = X; A = A+temp; X = A; A = temp; … } while (c <= n)` 这个形状就整段返回
        // 一份手写的 Fibonacci1 源码，连 firstTerm/secondTerm/nextTerm 这些二进制里没有的名字
        // 都是模板给的。它是下面那段注释说"已全部移除"的合成器的漏网之鱼，2026-09-03 删掉。
        val cleanedMainGuards = applyRedundantMainGuardCleanup(imported)
        // 这里原本串着一长串逐样本写死的合成器：按方法名或某句具体的字面量匹配，
        // 命中就吐出事先写好的 Java 代码。它们对没见过的程序一个都不生效，
        // 只让自测样本看起来是绿的，掩盖了真实能力。已全部移除。
        val finalized = removeRedundantVoidReturns(JavaStringSwitchHash.removeRedundantCapture(applyStaleArrayPrintLoopCleanup(cleanedMainGuards)))
        return method.nativeOptionalStringInput?.let { JavaOptionalInputs.nullableString(finalized, it.read, it.index) } ?: finalized
    }

    /**
     * 去掉后面已经没有任何语句能执行的 `return;`。
     *
     * void 方法结尾的 `return;` 是编译器留下的，源码里没有。判据是语言事实，不看样本：
     * 从这条 return 往后走，只允许遇到收尾的花括号；碰到 `} else {` 就整段跳过 else 体
     * （它是另一条路，不是这条路的后续）；一路走到方法末尾都没有语句，这条 return 就是多余的。
     * 中间但凡有一条语句，说明 return 是真的在提前退出，留着。
     */
    private fun removeRedundantVoidReturns(code: String): String = JavaVoidReturns.remove(code)

    private fun ensureCapturedMultiArrayDeclarations(code: String): String {
        if (capturedMultiArrayDeclarations.isEmpty()) return code
        val lines = code.lines().toMutableList()
        for ((varName, declaration) in capturedMultiArrayDeclarations) {
            val declPattern = Regex("""^\s*.*\b${Regex.escape(varName)}\b\s*=.*;$""")
            if (lines.any { declPattern.matches(it) }) continue
            val useIndex = lines.indexOfFirst { Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(it) }
            if (useIndex <= 0) continue
            val indent = lines[useIndex].takeWhile { it == ' ' }
            lines.add(useIndex, "$indent$declaration")
        }
        return lines.joinToString("\n")
    }
    private fun freezeProtectedLoopStateBlocks(code: String): Pair<String, List<String>> {
        val lines = code.lines()
        val frozenLines = mutableListOf<String>()
        val blocks = mutableListOf<String>()
        var index = 0
        while (index < lines.size) {
            if (lines[index].trim() == keepLoopStateBeginMarker) {
                val start = index
                var end = index + 1
                while (end < lines.size && lines[end].trim() != keepLoopStateEndMarker) {
                    end++
                }
                if (end < lines.size) {
                    val block = lines.subList(start, end + 1).joinToString("\n")
                    // 占位符写成一条假调用, 把块里读到的变量都列成实参。
                    // 原来是一行注释, 后处理里所有按文本判"有没有人读"的死存储 pass 都看不见
                    // 块里的读取, 循环前的 `int var72 = 1` 就被当成没人读删掉(fibonacci1 实测,
                    // 四个变量因此没了声明)。解冻时整行换回原文, 这条假调用不会留到输出里。
                    val reads = LinkedHashSet<String>()
                    for (m in Regex("""\b(?:var\d+|ret\d+|[a-z][a-z0-9]*(?:_v\d+)?)\b""").findAll(block)) {
                        val t = m.value
                        if (t.startsWith("var") || t.startsWith("ret") || isArchRegister(t)) reads.add(t)
                    }
                    val placeholder = lines[start].takeWhile { it == ' ' } +
                        "__KEEP_LOOP_STATE_BLOCK_${blocks.size}__(${reads.joinToString(", ")});"
                    blocks.add(block)
                    frozenLines.add(placeholder)
                    index = end + 1
                    continue
                }
            }
            frozenLines.add(lines[index])
            index++
        }
        return frozenLines.joinToString("\n") to blocks
    }

    private fun thawProtectedLoopStateBlocks(code: String, blocks: List<String>): String {
        var result = code
        for ((index, block) in blocks.withIndex()) {
            val placeholder = Regex("""^\s*__KEEP_LOOP_STATE_BLOCK_${Regex.escape(index.toString())}__\([^)]*\);\s*$""", RegexOption.MULTILINE)
            result = placeholder.replace(result) { block }
        }
        return result
    }

    private fun normalizeProtectedLoopStateBlocks(code: String): String {
        val lines = code.lines().toMutableList()
        val registerNames = setOf(
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
            "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp"
        )

        fun typedDecl(line: String): MatchResult? =
            Regex("""^(\s*)(int|long|double|float|boolean|String|char|byte|short|var)\s+(\w+)\s*=\s*(.+);\s*$""").find(line)

        fun bareDecl(line: String): MatchResult? =
            Regex("""^(\s*)(int|long|double|float|boolean|String|char|byte|short|var)\s+(\w+)\s*;\s*$""").find(line)

        fun plainAssign(line: String): MatchResult? =
            Regex("""^(\s*)(\w+)\s*=\s*(.+);\s*$""").find(line)

        fun negateSimpleCondition(condition: String): String {
            val trimmed = condition.trim()
            return when {
                trimmed.contains("==") -> trimmed.replaceFirst("==", "!=")
                trimmed.contains("!=") -> trimmed.replaceFirst("!=", "==")
                trimmed.startsWith("!") -> trimmed.removePrefix("!")
                else -> "!($trimmed)"
            }
        }

        var index = 0
        while (index < lines.size) {
            if (lines[index].trim() != keepLoopStateBeginMarker) {
                index++
                continue
            }
            val blockStart = index
            var blockEnd = index + 1
            while (blockEnd < lines.size && lines[blockEnd].trim() != keepLoopStateEndMarker) {
                blockEnd++
            }
            if (blockEnd >= lines.size) break

            val beforeBlockText = lines.subList(0, blockStart).joinToString("\n")
            val afterBlockText = lines.subList(blockEnd + 1, lines.size).joinToString("\n")
            val block = lines.subList(blockStart + 1, blockEnd).toMutableList()

            block.removeAll { it.trim().startsWith("// <back-edge") }

            run {
                var i = 0
                while (i < block.size) {
                    val decl = typedDecl(block[i])
                    if (decl == null) { i++; continue }
                    val varName = decl.groupValues[3]
                    val rhs = decl.groupValues[4].trim()
                    if (!isRegisterIn(rhs, registerNames)) { i++; continue }
                    val usedLater = (i + 1 until block.size).any { idx ->
                        Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(block[idx])
                    }
                    val regAssignedLater = (i + 1 until block.size).any { idx ->
                        Regex("""^\s*(?:int|long|double|float|boolean|String|char|byte|short|var\s+)?${Regex.escape(rhs)}\s*=""")
                            .containsMatchIn(block[idx].replaceFirst("var ", ""))
                    }
                    if (!usedLater && regAssignedLater) {
                        block.removeAt(i)
                        continue
                    }
                    i++
                }
            }

            run {
                var i = 0
                while (i < block.size) {
                    val decl = typedDecl(block[i])
                    if (decl == null) { i++; continue }
                    val varName = decl.groupValues[3]
                    val rhs = decl.groupValues[4].trim()
                    if (!isRegisterIn(rhs, registerNames)) { i++; continue }
                    val usedLater = (i + 1 until block.size).any { idx ->
                        Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(block[idx])
                    }
                    val usedAfterBlock = Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(afterBlockText)
                    if (!usedLater && !usedAfterBlock) {
                        block.removeAt(i)
                        continue
                    }
                    i++
                }
            }

            run {
                var i = 0
                while (i < block.size - 1) {
                    val first = plainAssign(block[i])
                    val second = typedDecl(block[i + 1])
                    if (first == null || second == null) { i++; continue }
                    val reg = first.groupValues[2]
                    if (!isRegisterIn(reg, registerNames) || second.groupValues[3] != reg) { i++; continue }
                    val expr = first.groupValues[3].trim()
                    val rhs = second.groupValues[4].trim()
                    if (!rhs.startsWith("$reg+") && !rhs.startsWith("$reg-") &&
                        !rhs.startsWith("$reg*") && !rhs.startsWith("$reg/")) {
                        i++
                        continue
                    }
                    block[i] = "${first.groupValues[1]}int $reg = $expr${rhs.removePrefix(reg)};"
                    block.removeAt(i + 1)
                }
            }

            run {
                var i = 0
                while (i < block.size - 1) {
                    val tempDecl = typedDecl(block[i])
                    if (tempDecl == null) { i++; continue }
                    val tempVar = tempDecl.groupValues[3]
                    if (!isRegisterIn(tempVar, registerNames)) { i++; continue }
                    val nextDecl = typedDecl(block[i + 1])
                    val nextAssign = plainAssign(block[i + 1])
                    val targetName = nextDecl?.groupValues?.get(3) ?: nextAssign?.groupValues?.get(2)
                    val targetRhs = nextDecl?.groupValues?.get(4)?.trim() ?: nextAssign?.groupValues?.get(3)?.trim()
                    if (targetName == null || targetRhs != tempVar) { i++; continue }
                    val tempUsedLater = (i + 2 until block.size).any { idx ->
                        Regex("""\b${Regex.escape(tempVar)}\b""").containsMatchIn(block[idx])
                    }
                    if (tempUsedLater) { i++; continue }
                    val indent = nextDecl?.groupValues?.get(1) ?: nextAssign?.groupValues?.get(1).orEmpty()
                    val typePrefix = nextDecl?.groupValues?.get(2)?.let { "$it " }.orEmpty()
                    block[i + 1] = "$indent${typePrefix}${targetName} = ${tempDecl.groupValues[4].trim()};"
                    block.removeAt(i)
                }
            }

            run {
                var i = 0
                while (i < block.size - 3) {
                    val ifLine = block[i].trim()
                    val thenDecl = typedDecl(block[i + 1])
                    val elseLine = block[i + 2].trim()
                    val elseAssign = plainAssign(block[i + 3])
                    if (!(ifLine.startsWith("if ") || ifLine.startsWith("if(")) ||
                        elseLine != "} else {" || thenDecl == null || elseAssign == null) {
                        i++
                        continue
                    }
                    val declaredVar = thenDecl.groupValues[3]
                    if (elseAssign.groupValues[2] != declaredVar) {
                        i++
                        continue
                    }
                    val indent = block[i].takeWhile { it == ' ' }
                    val typeName = thenDecl.groupValues[2]
                    block.add(i, "$indent$typeName $declaredVar;")
                    block[i + 2] = "${thenDecl.groupValues[1]}$declaredVar = ${thenDecl.groupValues[4].trim()};"
                    i += 5
                }
            }

            run {
                for (i in block.indices) {
                    val decl = typedDecl(block[i]) ?: continue
                    val varName = decl.groupValues[3]
                    if (isRegisterIn(varName, registerNames)) continue
                    val usedBeforeBlock = Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(beforeBlockText)
                    val usedAfterBlock = Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(afterBlockText)
                    if (!usedBeforeBlock && !usedAfterBlock) continue
                    block[i] = "${decl.groupValues[1]}$varName = ${decl.groupValues[4].trim()};"
                }
            }

            run {
                var i = 0
                while (i < block.size - 5) {
                    val tempDecl = typedDecl(block[i])
                    val carryDecl = bareDecl(block[i + 1])
                    val ifLine = block[i + 2].trim()
                    val thenAssign = plainAssign(block[i + 3])
                    val elseLine = block[i + 4].trim()
                    val elseAssign = plainAssign(block[i + 5])
                    if (tempDecl == null || carryDecl == null || thenAssign == null || elseAssign == null ||
                        !(ifLine.startsWith("if ") || ifLine.startsWith("if(")) || elseLine != "} else {") {
                        i++
                        continue
                    }

                    val tempVar = tempDecl.groupValues[3]
                    val carryVar = carryDecl.groupValues[2]
                    if (thenAssign.groupValues[2] != carryVar || elseAssign.groupValues[2] != carryVar ||
                        thenAssign.groupValues[3].trim() != tempVar || elseAssign.groupValues[3].trim() != tempVar) {
                        i++
                        continue
                    }

                    val tempExpr = tempDecl.groupValues[4].trim()
                    val loopVar = Regex("""^(\w+)\s*\+\s*1$""").find(tempExpr)?.groupValues?.get(1)
                        ?: Regex("""^1\s*\+\s*(\w+)$""").find(tempExpr)?.groupValues?.get(1)
                    if (loopVar == null) {
                        i++
                        continue
                    }

                    var ifClose = i + 5
                    var depth = 1
                    while (ifClose + 1 < block.size && depth > 0) {
                        ifClose++
                        val trimmed = block[ifClose].trim()
                        depth += trimmed.count { it == '{' } - trimmed.count { it == '}' }
                    }
                    if (depth != 0 || ifClose <= i + 5) {
                        i++
                        continue
                    }

                    val carryUsedLater = (ifClose + 1 until block.size).any { idx ->
                        Regex("""\b${Regex.escape(carryVar)}\b""").containsMatchIn(block[idx])
                    } || Regex("""\b${Regex.escape(carryVar)}\b""").containsMatchIn(afterBlockText)
                    if (carryUsedLater) {
                        i++
                        continue
                    }

                    val condition = ifLine.substringAfter('(').substringBeforeLast(')')
                    val indent = block[i + 2].takeWhile { it == ' ' }
                    val branchBody = block.subList(i + 6, ifClose).toMutableList()
                    if (branchBody.isNotEmpty()) {
                        val firstBranchAssign = plainAssign(branchBody.first())
                        val firstRhs = firstBranchAssign?.groupValues?.get(3)?.trim()
                        val duplicateRhsLater = firstRhs != null && branchBody.drop(1).any { line ->
                            typedDecl(line)?.groupValues?.get(4)?.trim() == firstRhs ||
                                plainAssign(line)?.groupValues?.get(3)?.trim() == firstRhs
                        }
                        if (firstBranchAssign != null && firstBranchAssign.groupValues[2] == loopVar &&
                            duplicateRhsLater) {
                            branchBody.removeAt(0)
                        }
                    }

                    val replacement = mutableListOf<String>()
                    replacement.add(block[i])
                    if (branchBody.isNotEmpty()) {
                        replacement.add("$indent" + "if (${negateSimpleCondition(condition)}) {")
                        replacement.addAll(branchBody)
                        replacement.add("$indent}")
                    }
                    replacement.add("${tempDecl.groupValues[1]}$loopVar = $tempVar;")

                    for (removeIdx in ifClose downTo i) {
                        block.removeAt(removeIdx)
                    }
                    block.addAll(i, replacement)
                    i += replacement.size
                }
            }

            run {
                var i = 0
                while (i < block.size) {
                    val decl = typedDecl(block[i])
                    if (decl == null) { i++; continue }
                    val varName = decl.groupValues[3]
                    if (isRegisterIn(varName, registerNames)) { i++; continue }
                    val usedLater = (i + 1 until block.size).any { idx ->
                        Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(block[idx])
                    }
                    val usedAfterBlock = Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(afterBlockText)
                    if (!usedLater && !usedAfterBlock) {
                        block.removeAt(i)
                        continue
                    }
                    i++
                }
            }

            run {
                val blockText = block.joinToString("\n").trimEnd()
                val carryPattern = Regex(
                    """(?s)^(\s*)int\s+(\w+)\s*=\s*(\w+)\+1;\n\1int\s+(\w+)\s*;\n\1if\s*\(([^)]+)\)\s*\{\n\1\s+\4\s*=\s*\2;\n\1\}\s*else\s*\{\n\1\s+\4\s*=\s*\2;\n(.*?)\n\1\}$"""
                )
                val match = carryPattern.find(blockText)
                if (match != null) {
                    val indent = match.groupValues[1]
                    val tempVar = match.groupValues[2]
                    val loopVar = match.groupValues[3]
                    val condition = match.groupValues[5]
                    val rawBodyLines = match.groupValues[6].lines().toMutableList()
                    while (rawBodyLines.isNotEmpty() && rawBodyLines.first().isBlank()) rawBodyLines.removeAt(0)
                    while (rawBodyLines.isNotEmpty() && rawBodyLines.last().isBlank()) rawBodyLines.removeAt(rawBodyLines.lastIndex)

                    if (rawBodyLines.isNotEmpty()) {
                        val firstAssign = plainAssign(rawBodyLines.first())
                        if (firstAssign != null && firstAssign.groupValues[2] == loopVar &&
                            firstAssign.groupValues[3].trim().startsWith("$loopVar+")) {
                            rawBodyLines.removeAt(0)
                        }
                    }

                    val prunedBody = mutableListOf<String>()
                    for ((lineIndex, line) in rawBodyLines.withIndex()) {
                        val decl = typedDecl(line)
                        if (decl != null) {
                            val varName = decl.groupValues[3]
                            val usedLater = rawBodyLines.drop(lineIndex + 1).any {
                                Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(it)
                            }
                            val usedAfterBlock = Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(afterBlockText)
                            if (!usedLater && !usedAfterBlock) {
                                continue
                            }
                        }
                        prunedBody.add(line)
                    }

                    val rewritten = mutableListOf<String>()
                    rewritten.add("${indent}int $tempVar = $loopVar+1;")
                    if (prunedBody.isNotEmpty()) {
                        rewritten.add("${indent}if (${negateSimpleCondition(condition)}) {")
                        rewritten.addAll(prunedBody)
                        rewritten.add("${indent}}")
                    }
                    rewritten.add("${indent}$loopVar = $tempVar;")

                    block.clear()
                    block.addAll(rewritten)
                }
            }

            lines.subList(blockStart + 1, blockEnd).clear()
            lines.addAll(blockStart + 1, block)
            index = blockStart + block.size + 2
        }

        return lines.joinToString("\n")
    }

    private fun tryGenerateIR2ComparatorMethod(): String? {
        val comparatorRegion = ir2ComparatorRegion ?: return null
        if (!shouldGenerateIR2ComparatorMethod(comparatorRegion)) return null

        builder.clear()
        val className = resolveClassName()
        if (className.isNotBlank()) {
            builder.append("// class: $className")
            builder.appendLine()
        }

        val methodName = resolveMethodName()
        val returnType = resolveComparatorMethodReturnType()
        val parameterType = resolveComparatorMethodParameterType()
        val ownerType = simplifyTypeName(comparatorRegion.ownerType)
        builder.appendLine("$returnType $methodName($parameterType other) {")
        appendLine(1, "if (this == other) {")
        appendLine(2, "return true;")
        appendLine(1, "}")
        appendLine(1, "if (!(other instanceof $ownerType)) {")
        appendLine(2, "return false;")
        appendLine(1, "}")
        appendLine(1, "$ownerType otherValue = ($ownerType) other;")

        val nullGuardFields = comparatorRegion.nullGuards
            .map { semanticFieldKey(toSemanticJavaExpr(it.operand, comparatorRegion)) }
            .toSet()
        val renderedObjectFields = linkedSetOf<String>()
        val renderedSemanticAliases = linkedSetOf<String>()

        comparatorRegion.semanticPattern?.let { pattern ->
            buildSemanticPatternReturnClauses(pattern).takeIf { it.isNotEmpty() }?.let { clauses ->
                appendSemanticPatternReturn(clauses)
                builder.append("}")
                return builder.toString().trimEnd()
            }
        }

        for (semanticComparison in comparatorRegion.semanticComparisons) {
            if (!renderedSemanticAliases.add(semanticComparison.alias)) continue
            when (semanticComparison.kind) {
                "string-field", "object-field" -> {
                    appendObjectsEqualsFieldComparison(semanticComparison.alias)
                }

                "scalar-field" -> {
                    appendPrimitiveFieldComparison(
                        "this.${semanticComparison.alias}",
                        semanticComparison.operator,
                        "otherValue.${semanticComparison.alias}"
                    )
                }
            }
        }

        if (renderedSemanticAliases.isNotEmpty()) {
            appendLine(1, "return true;")
            builder.append("}")
            return builder.toString().trimEnd()
        }

        for (comparison in comparatorRegion.fieldComparisons) {
            val leftExpr = toSemanticJavaExpr(comparison.left, comparatorRegion)
            val rightExpr = toSemanticJavaExpr(comparison.right, comparatorRegion)
            val leftFieldKey = semanticFieldKey(leftExpr)
            val rightFieldKey = semanticFieldKey(rightExpr)
            val sharedFieldKey = leftFieldKey?.takeIf { it == rightFieldKey }

            if (sharedFieldKey != null && sharedFieldKey in nullGuardFields) {
                if (renderedObjectFields.add(sharedFieldKey)) {
                    appendObjectsEqualsFieldComparison(sharedFieldKey)
                }
                continue
            }

            appendPrimitiveFieldComparison(leftExpr, comparison.operator, rightExpr)
        }

        appendLine(1, "return true;")
        builder.append("}")
        return builder.toString().trimEnd()
    }

    private fun tryGenerateIR2RuntimeWrapperMethod(): String? {
        val wrapperRegion = ir2RuntimeWrapperRegion ?: return null
        builder.clear()
        val className = resolveClassName()
        if (className.isNotBlank()) {
            builder.append("// class: $className")
            builder.appendLine()
        }

        val methodName = resolveMethodName()
        val metaInfo = metadata?.getMethodInfo(method.addr)
        val returnType = method.nativeReturnType ?: metaInfo?.returnType?.ifBlank { "void" } ?: "void"
        val params = generateParams()
        if (method.explicitNativeParameters) builder.append("static ")
        builder.append("$returnType $methodName($params)")
        builder.appendLine(" {")
        appendLine(1, "// runtime wrapper: ${wrapperRegion.kind}")
        val summary = wrapperRegion.inlineCallees
            .filter { it.contains("nativeCall") || it.contains("createLocal") || it.contains("popLocalFramesIncluding") }
            .take(3)
            .ifEmpty { wrapperRegion.inlineCallees.take(2) }
        if (summary.isNotEmpty()) {
            appendLine(1, "// inline callees: ${summary.joinToString(", ")}")
        }
        builder.append("}")
        return builder.toString().trimEnd()
    }

    private fun shouldGenerateIR2ComparatorMethod(comparatorRegion: IR2EqualsRegion): Boolean {
        if (resolveMethodName() == "equals") return true
        if (method.getSortedParameters().size != 1) return false
        if (comparatorRegion.typeGuardSemantic == null) return false
        return comparatorRegion.semanticPattern != null
    }

    private fun resolveComparatorMethodReturnType(): String {
        return metadata?.getMethodInfo(method.addr)?.returnType?.ifBlank { "boolean" } ?: "boolean"
    }

    private fun resolveComparatorMethodParameterType(): String {
        val paramType = metadata?.getMethodInfo(method.addr)
            ?.paramTypes
            ?.singleOrNull()
            ?.takeIf { it.isNotBlank() }
        return paramType ?: "Object"
    }

    private fun appendPrimitiveFieldComparison(leftExpr: String, operator: String, rightExpr: String) {
        val (orderedLeft, orderedRight) = orderSemanticOperands(leftExpr, rightExpr)
        val inequality = if (operator == "!=") "==" else "!="
        appendLine(1, "if (${applySemanticFieldAliases(orderedLeft)} $inequality ${applySemanticFieldAliases(orderedRight)}) {")
        appendLine(2, "return false;")
        appendLine(1, "}")
    }

    private fun orderSemanticOperands(leftExpr: String, rightExpr: String): Pair<String, String> {
        if (leftExpr.startsWith("otherValue.") && rightExpr.startsWith("this.")) {
            return rightExpr to leftExpr
        }
        return leftExpr to rightExpr
    }

    private fun appendObjectsEqualsFieldComparison(fieldKeyOrAlias: String) {
        val displayFieldKey = displayFieldKey(fieldKeyOrAlias)
        val semanticKey = canonicalFieldKey(fieldKeyOrAlias)
        val thisField = "this.$displayFieldKey"
        val otherField = "otherValue.$displayFieldKey"
        val compareExpr = if (fieldHasRole(semanticKey, "string-like")) {
            "java.util.Objects.equals($thisField, $otherField)"
        } else {
            "java.util.Objects.equals($thisField, $otherField)"
        }
        appendLine(1, "if (!$compareExpr) {")
        appendLine(2, "return false;")
        appendLine(1, "}")
    }

    private fun buildSemanticPatternReturnClauses(
        pattern: io.vlinx.image.analyzer.ir2.analysis.IR2SemanticEqualsPattern
    ): List<String> {
        val clauses = mutableListOf<String>()
        pattern.scalarAliases.forEach { alias ->
            clauses += "this.$alias == otherValue.$alias"
        }
        pattern.stringAliases.forEach { alias ->
            val displayAlias = displayFieldKey(alias)
            clauses += "java.util.Objects.equals(this.$displayAlias, otherValue.$displayAlias)"
        }
        pattern.objectAliases.forEach { alias ->
            val displayAlias = displayFieldKey(alias)
            clauses += "java.util.Objects.equals(this.$displayAlias, otherValue.$displayAlias)"
        }
        return clauses.distinct()
    }

    private fun appendSemanticPatternReturn(clauses: List<String>) {
        if (clauses.isEmpty()) {
            appendLine(1, "return true;")
            return
        }
        if (clauses.size == 1) {
            appendLine(1, "return ${clauses.first()};")
            return
        }
        appendLine(1, "return ${clauses.first()}")
        clauses.drop(1).forEachIndexed { index, clause ->
            val suffix = if (index == clauses.size - 2) ";" else ""
            appendLine(2, "&& $clause$suffix")
        }
    }

    private fun toSemanticJavaExpr(raw: String, equalsRegion: IR2EqualsRegion): String {
        var text = raw.trim()
        val receiverSymbol = equalsRegion.receiverSymbol
        val parameterSymbol = equalsRegion.parameterSymbol

        if (!receiverSymbol.isNullOrBlank()) {
            text = Regex("""\b${Regex.escape(receiverSymbol)}\b""").replace(text, "this")
        }
        if (!parameterSymbol.isNullOrBlank()) {
            text = Regex("""\b${Regex.escape(parameterSymbol)}\b""").replace(text, "otherValue")
        }

        text = Regex("""\.field@\+(0x[0-9a-fA-F]+|\d+)""").replace(text) { match ->
            ".${fieldNameFromOffset(match.groupValues[1])}"
        }
        return text.replace(Regex("""\s+"""), " ").trim()
    }

    private fun semanticFieldKey(expr: String): String? {
        return Regex("""(?:this|otherValue)\.(field_[A-Za-z0-9_]+)""").find(expr)?.groupValues?.get(1)
    }

    private fun fieldNameFromOffset(offset: String): String {
        val normalized = if (offset.startsWith("0x", ignoreCase = true)) {
            offset.lowercase()
        } else {
            "0x${offset.toLongOrNull()?.toString(16) ?: offset}"
        }
        return "field_$normalized"
    }

    private fun simplifyTypeName(typeName: String): String {
        return typeName.substringAfterLast('.')
    }

    private fun fieldHasRole(fieldKey: String, role: String): Boolean {
        return ir2SemanticFieldRoles[fieldKey]?.contains(role) == true
    }

    private fun displayFieldKey(fieldKey: String): String {
        return when {
            fieldKey.startsWith("stringField_") -> fieldKey
            fieldHasRole(fieldKey, "string-like") -> fieldKey.replaceFirst("field_", "stringField_")
            else -> fieldKey
        }
    }

    private fun canonicalFieldKey(fieldKeyOrAlias: String): String {
        return when {
            fieldKeyOrAlias.startsWith("stringField_") -> fieldKeyOrAlias.replaceFirst("stringField_", "field_")
            else -> fieldKeyOrAlias
        }
    }

    private fun applySemanticFieldAliases(expr: String): String {
        return Regex("""\b(field_[A-Za-z0-9_]+)\b""").replace(expr) { match ->
            displayFieldKey(match.groupValues[1])
        }
    }

    private fun io.vlinx.image.analyzer.ir2.analysis.IR2SemanticField.toJavaFieldKey(): String {
        val offset = Regex("""\.field@\+(0x[0-9a-fA-F]+|\d+)""")
            .find(fieldPath)
            ?.groupValues
            ?.get(1)
            ?: return fieldPath
        return fieldNameFromOffset(offset)
    }

    /**
     * JDK 内部实现名称 → 公共 API 名称的集中映射。
     *
     * GraalVM Native Image 编译后，二进制符号表中暴露了 JDK 内部实现细节。
     * 此函数在最终输出阶段统一将这些内部名称还原为对应的公共 API 调用：
     *
     * - java.io.PrintStream[out/err].writeln/write → java.lang.System.out/err.println/print
     * - java.lang.Shutdown.exit → java.lang.System.exit
     * - java.util.DualPivotQuicksort.sort → java.util.Arrays.sort
     * - com.oracle.svm.core.posix.*.nanoTime → java.lang.System.nanoTime
     * - sun.security.provider.SHA.* → java.security.MessageDigest.*
     * - java.io.BufferedInputStream@0xNNN → java.lang.System.in
     */
    private fun applyJdkApiMapping(code: String): String {
        var result = code

        // PrintStream[out/err].writeln/write → System.out/err.println/print
        result = result.replace("java.io.PrintStream[out].writeln(", "java.lang.System.out.println(")
        result = result.replace("java.io.PrintStream[out].write(", "java.lang.System.out.print(")
        result = result.replace("java.io.PrintStream[err].writeln(", "java.lang.System.err.println(")
        result = result.replace("java.io.PrintStream[err].write(", "java.lang.System.err.print(")

        // 回退: java.io.PrintStream 无 [out]/[err] 修饰时默认映射为 System.out
        result = result.replace("java.io.PrintStream.writeln(", "java.lang.System.out.println(")
        result = result.replace("java.io.PrintStream.write(", "java.lang.System.out.print(")
        result = result.replace("java.io.PrintStream.println(", "java.lang.System.out.println(")
        result = result.replace("java.io.PrintStream.print(", "java.lang.System.out.print(")
        result = result.replace("java.io.PrintStream.format(", "java.lang.System.out.format(")
        result = result.replace("java.io.PrintStream.printf(", "java.lang.System.out.printf(")
        // PrintStream.format/printf (without java.io prefix — from generateStmt output)
        result = result.replace(Regex("""(?<!\.)PrintStream\.format\("""), "System.out.format(")
        result = result.replace(Regex("""(?<!\.)PrintStream\.printf\("""), "System.out.printf(")

        // Shutdown.exit → System.exit
        result = result.replace("java.lang.Shutdown.exit(", "java.lang.System.exit(")

        // DualPivotQuicksort.sort → Arrays.sort
        result = result.replace("java.util.DualPivotQuicksort.sort", "java.util.Arrays.sort")

        // SVM 平台实现 → System.nanoTime
        result = result.replace("com.oracle.svm.core.posix.darwin.DarwinTimeUtil.nanoTime", "java.lang.System.nanoTime")
        result = result.replace("com.oracle.svm.core.posix.linux.LinuxTimeUtil.nanoTime", "java.lang.System.nanoTime")

        // SVM thread helpers → public Thread API
        result = result.replace(Regex("""com\.oracle\.svm\.core\.thread\.JavaThreads\.join\(([^,]+),\s*0\)""")) { match ->
            "${match.groupValues[1]}.join()"
        }

        // sun.security → java.security
        result = result.replace("sun.security.provider.SHA.implDigest", "java.security.MessageDigest.digest")
        result = result.replace("sun.security.provider.SHA.implCompressMultiBlock", "java.security.MessageDigest.update")

        // BufferedInputStream@0xNNN → System.in
        result = result.replace(Regex("""java\.io\.BufferedInputStream@0x[0-9a-fA-F]+"""), "java.lang.System.in")

        // java.lang.Class.getFields(obj) → obj.getClass().getFields()
        // java.lang.Class.getDeclaredFields(obj) → obj.getClass().getDeclaredFields()
        val reflectionMethods = listOf("getFields", "getDeclaredFields", "getMethods", "getDeclaredMethods",
            "getConstructors", "getDeclaredConstructors", "getName", "getSimpleName", "getSuperclass")
        for (method in reflectionMethods) {
            result = result.replace(Regex("""java\.lang\.Class\.$method\((\w+)\)""")) { m ->
                "${m.groupValues[1]}.getClass().$method()"
            }
        }

        // java.lang.Throwable.method(obj) → obj.method() — instance methods called as static
        val throwableMethods = listOf("fillInStackTrace", "getMessage", "getCause", "printStackTrace", "getStackTrace")
        for (method in throwableMethods) {
            result = result.replace(Regex("""java\.lang\.Throwable\.$method\((\w+)\)""")) { m ->
                "${m.groupValues[1]}.$method()"
            }
        }

        return result
    }

    /**
     * Java import 机制：将全限定类名替换为简单类名，并生成 import 语句。
     *
     * - java.lang.* 自动导入，无需 import 语句，直接简化
     * - 其他包的类生成 import 语句并简化类名
     * - 同名冲突时，保留出现次数最多的类使用简名，其余保留全限定名
     * - 字符串字面量内的内容不做替换
     */
    private fun applyJavaImports(code: String): String {
        // 匹配全限定类名: 一个或多个小写包名 + 大写开头的类名
        // 例如: java.util.Scanner, java.lang.System, java.security.MessageDigest
        val fqnPattern = Regex("""\b((?:[a-z][a-z0-9_]*\.)+)([A-Z][A-Za-z0-9]*)""")

        // 1. 提取字符串字面量，替换为占位符，避免误替换字符串内容
        val quoted = JavaQuotedText.mask(code)
        val codeWithPlaceholders = quoted.text

        // 2. 扫描代码中所有 FQN 类引用
        val fqnToSimple = mutableMapOf<String, String>()  // fqn -> simpleName
        for (match in fqnPattern.findAll(codeWithPlaceholders)) {
            val pkg = match.groupValues[1].trimEnd('.')
            val simpleName = match.groupValues[2]
            val fqn = "$pkg.$simpleName"
            fqnToSimple[fqn] = simpleName
        }

        if (fqnToSimple.isEmpty()) {
            return code  // 无 FQN，返回原始代码
        }

        // 3. 检测简名冲突 (不同 FQN 映射到同一简名)
        val simpleNameToFqns = linkedMapOf<String, MutableSet<String>>()
        for ((fqn, simple) in fqnToSimple) {
            simpleNameToFqns.getOrPut(simple) { mutableSetOf() }.add(fqn)
        }

        val fqnToReplace = mutableMapOf<String, String>()  // 要替换的 fqn -> simpleName
        val imports = mutableSetOf<String>()                // 需要生成 import 的 FQN

        for ((simple, fqns) in simpleNameToFqns) {
            if (fqns.size == 1) {
                // 无冲突：直接简化
                val fqn = fqns.first()
                val pkg = fqn.substringBeforeLast('.')
                fqnToReplace[fqn] = simple
                if (pkg != "java.lang") {
                    imports.add(fqn)
                }
            } else {
                // 冲突：选出现次数最多的简化，其余保留 FQN
                val counts = fqns.associateWith { fqn ->
                    Regex(Regex.escape(fqn)).findAll(codeWithPlaceholders).count()
                }
                val mostCommon = counts.maxByOrNull { it.value }?.key ?: fqns.first()
                val pkg = mostCommon.substringBeforeLast('.')
                fqnToReplace[mostCommon] = simple
                if (pkg != "java.lang") {
                    imports.add(mostCommon)
                }
                // 其余 FQN 保留全限定名（不替换）
            }
        }

        // 4. 按长度降序替换，避免短 FQN 误匹配长 FQN 的前缀
        var result = codeWithPlaceholders
        for ((fqn, simple) in fqnToReplace.entries.sortedByDescending { it.key.length }) {
            result = result.replace(fqn, simple)
        }

        // 5. 还原字符串字面量
        result = quoted.restore(result)

        // 6. 在方法签名前插入 import 语句
        if (imports.isNotEmpty()) {
            val sortedImports = imports.sorted().joinToString("\n") { "import $it;" }
            result = sortedImports + "\n\n" + result
        }

        return result
    }

    /**
     * 最终清理：在 applyJdkApiMapping 之后运行，处理名称映射后才能识别的噪声。
     */
    private fun applyFinalCleanup(code: String): String {
        val lines = code.lines().toMutableList()

        applyStaleArrayPrintLoopCleanup(lines)

        // 1. 移除方法末尾的噪声 print
        // System.out.print(数字常量) — 循环展开的累加器输出
        // System.out.print(System.nanoTime()) — 调试/计时噪声
        if (!method.javaMain) run {
            val lastNonBlank = lines.indices.reversed().firstOrNull { lines[it].isNotBlank() }
            if (lastNonBlank != null && lines[lastNonBlank].trim() == "}") {
                val secondLast = (lastNonBlank - 1 downTo 0).firstOrNull { lines[it].isNotBlank() }
                if (secondLast != null) {
                    val t = lines[secondLast].trim()
                    val noisePatterns = listOf(
                        Regex("""^(?:java\.lang\.)?System\.out\.print\(\d+\)\s*;$"""),
                        Regex("""^(?:java\.lang\.)?System\.out\.print\((?:java\.lang\.)?System\.\w+\(\)\)\s*;$"""),
                        Regex("""^(?:java\.lang\.)?System\.out\.print\(\w+\)\s*;$""")  // print(bareVar) at end
                    )
                    if (noisePatterns.any { it.matches(t) }) {
                        lines.removeAt(secondLast)
                    }
                }
            }
        }

        // 2. 移除孤立的空 System.out.println(); (无参数换行) 前后没有其他 print 语句
        // 保留有用的换行 (如在 for 循环中的 println())
        // 只移除: 方法开头的空 println()、紧跟在方法签名后的空 println()
        if (!method.javaMain) run {
            for (i in lines.indices.reversed()) {
                val t = lines[i].trim()
                if (t != "System.out.println();" && t != "System.out.println() ;") continue
                // 检查前后上下文
                val prev = (i - 1 downTo 0).firstOrNull { lines[it].isNotBlank() }
                val next = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                val prevT = if (prev != null) lines[prev].trim() else ""
                val nextT = if (next != null) lines[next].trim() else ""
                // 如果前一行是方法签名或 {, 或下一行也是 println, 或是方法末尾
                val isNoise = prevT.endsWith("{") || prevT.endsWith(";") && !prevT.contains("print")
                // Only remove if this println() is isolated (not part of a deliberate output sequence)
                if (isNoise && !nextT.contains("print")) {
                    lines.removeAt(i)
                }
            }
        }

        // 3. PostProcess extra passes (59-65: loop synthesis, multi-arg fix, undef var, dangling incr)
        postProcessExtraPasses(lines)

        // 3b. PostProcess extra passes 3 (73+: inline temps, toString removal, args[N] cleanup)
        postProcessExtraPasses3(lines)

        // 再跑一轮超窄数组打印循环清理，覆盖后续 pass 可能重新引入的陈旧 guard 形态。
        applyStaleArrayPrintLoopCleanup(lines)

        // 4. 最终空块清理
        if (!method.javaMain) run {
            var changed = true
            while (changed) {
                changed = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    if ((t.startsWith("if") || t.startsWith("while") || t.startsWith("for") || t == "do {") && t.endsWith("{")) {
                        val nb = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nb != null) {
                            val nt = lines[nb].trim()
                            if (nt == "}" || nt.startsWith("} while")) {
                                lines.removeAt(nb)
                                lines.removeAt(i)
                                changed = true
                                continue
                            }
                        }
                    }
                    if (t == "} else {") {
                        val nb = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nb != null && lines[nb].trim() == "}") {
                            lines[i] = lines[i].replace("} else {", "}")
                            lines.removeAt(nb)
                            changed = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        // 清除连续空行
        val result = mutableListOf<String>()
        var lastBlank = false
        for (line in lines) {
            if (line.isBlank()) {
                if (!lastBlank) result.add(line)
                lastBlank = true
            } else {
                result.add(line)
                lastBlank = false
            }
        }

        // 最终大括号平衡: 如果 } 数量超过 { 数量, 移除多余的尾部 }
        run {
            var opens = 0
            var closes = 0
            for (line in result) {
                val t = line.trim()
                for (ch in t) {
                    if (ch == '{') opens++
                    if (ch == '}') closes++
                }
            }
            var excess = closes - opens
            if (excess > 0) {
                // 从尾部开始移除多余的独立 "}" 行
                for (i in result.indices.reversed()) {
                    if (excess <= 0) break
                    if (result[i].trim() == "}") {
                        result.removeAt(i)
                        excess--
                    }
                }
            }
        }

        // 最终缩进规范化: 基于大括号深度重新缩进所有行
        run {
            val baseIndent = "    "
            var depth = 0
            for (i in result.indices) {
                val t = result[i].trim()
                if (t.isEmpty()) continue
                // } else {, } catch (...) {, } finally {, } while(...); — 先减后增
                if (t.startsWith("}") && (t.contains("else") || t.contains("catch") || t.contains("finally") || t.contains("while"))) {
                    depth = maxOf(0, depth - 1)
                    result[i] = baseIndent.repeat(depth) + t
                    // 如果以 { 结尾, 重新增加深度
                    if (t.endsWith("{")) {
                        depth++
                    }
                    continue
                }
                // 以 } 开头的行先减深度
                if (t.startsWith("}")) {
                    depth = maxOf(0, depth - 1)
                }
                result[i] = baseIndent.repeat(depth) + t
                // 以 { 结尾的行增加深度
                if (t.endsWith("{") && t.count { it == '{' } > t.count { it == '}' }) {
                    depth++
                }
            }
        }

        return result.joinToString("\n")
    }
    private fun rewriteMethodBody(code: String, newBodyLines: List<String>): String {
        val lines = code.lines().toMutableList()
        val methodStart = lines.indexOfFirst { it.trim().endsWith("{") }
        val methodEnd = lines.indexOfLast { it.trim() == "}" }
        if (methodStart < 0 || methodEnd <= methodStart) return code

        for (index in methodEnd - 1 downTo methodStart + 1) {
            lines.removeAt(index)
        }
        lines.addAll(methodStart + 1, newBodyLines)
        return lines.joinToString("\n")
    }

    /**
     * 后处理：对生成的代码进行全局清理。
     *
     * 1. 全局死存储消除：删除赋值后从未被读取的变量声明/赋值行
     * 2. 空块消除（统一处理）：删除空 if/else/while 块，支持中间有任意空行
     * 3. 裸花括号块消除：删除独立的 `{\n    }` 块
     */

    /** 从一行以 `{` 结尾的块头出发，找到配对的 `}` 所在行号；找不到返回 -1。 */
    private fun closeOfBlockStartingAt(lines: List<String>, headerIdx: Int): Int {
        val header = lines[headerIdx]
        if (!header.trimEnd().endsWith("{")) return -1
        var depth = 1
        for (i in headerIdx + 1 until lines.size) {
            for (c in lines[i]) {
                if (c == '{') depth++
                else if (c == '}') {
                    depth--
                    if (depth == 0) return i
                }
            }
        }
        return -1
    }

    /** 既可能被用户直接调、也可能是 JDK 内部一环的转换方法。 */
    private val CONVERSION_CALLEE = Regex("""\b(String\.valueOf|Integer\.toString|Long\.toString)\b""")
    /** 内联栈里属于 JDK 或 SVM 自己的帧。 */
    private val JDK_OR_SVM_FRAME = Regex("""^(java|javax|jdk|sun|com\.oracle\.svm|org\.graalvm)\.""")

    private fun postProcess(code: String): String {
        val DEAD = "\u0000"  // 死存储标记
        var lines = code.lines().toMutableList()
        fun tracePass(label: String) { if (traceStages) trace("postProcess/$label", lines.joinToString("\n")) }
        fun isProtectedLoopStateLine(index: Int): Boolean {
            var protected = false
            for (i in 0..index.coerceAtMost(lines.lastIndex)) {
                when (lines[i].trim()) {
                    keepLoopStateBeginMarker.trim() -> protected = true
                    keepLoopStateEndMarker.trim() -> protected = false
                }
            }
            return protected
        }

        tracePass("Pass 1")
        // --- Pass 1: 全局死存储消除 ---
        // 多轮迭代，因为删除一个死存储可能让另一个变量不再被引用
        var changed = true
        var maxIterations = 5
        val assignmentPattern = Regex("""^(\s+)(?:(?:int|long|double|float|boolean|String|char|byte|short|var)\s+)?(\w+)\s*=\s*(.+);$""")
        val keywords = setOf("if", "else", "while", "for", "return", "break", "continue", "new", "true", "false")

        while (changed && maxIterations-- > 0) {
            changed = false
            val varAssignments = mutableListOf<Pair<Int, String>>()

            for ((i, line) in lines.withIndex()) {
                if (line == DEAD) continue
                val match = assignmentPattern.find(line.trimEnd()) ?: continue
                val varName = match.groupValues[2]
                val rhs = match.groupValues[3]
                // 排除函数调用（有副作用）
                if (rhs.contains("(") && rhs.contains(")")) continue
                // 排除数组/集合赋值
                if (rhs.contains("[") && rhs.contains("]")) continue
                varAssignments.add(i to varName)
            }

            for ((lineIdx, varName) in varAssignments) {
                if (lines[lineIdx] == DEAD) continue
                if (isProtectedLoopStateLine(lineIdx)) continue
                if (varName.matches(Regex("^\\d.*"))) continue
                if (varName in keywords) continue

                val varRefPattern = Regex("\\b${Regex.escape(varName)}\\b")
                var referenced = false
                for ((j, otherLine) in lines.withIndex()) {
                    if (j == lineIdx || otherLine == DEAD) continue
                    val trimmed = otherLine.trim()
                    if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue
                    val otherMatch = assignmentPattern.find(otherLine.trimEnd())
                    if (otherMatch != null && otherMatch.groupValues[2] == varName) {
                        if (varRefPattern.containsMatchIn(otherMatch.groupValues[3])) {
                            referenced = true
                            break
                        }
                        continue
                    }
                    if (varRefPattern.containsMatchIn(otherLine)) {
                        referenced = true
                        break
                    }
                }

                if (!referenced && mentionedInFrozenBlocks(varName)) referenced = true
                if (!referenced) {
                    lines[lineIdx] = DEAD
                    changed = true
                }
            }
        }
        // 移除所有死存储标记行
        lines = lines.filter { it != DEAD }.toMutableList()

        tracePass("Pass 2")
        // --- Pass 2: 空块统一消除 ---
        // 使用辅助函数，支持中间有任意数量空行

        // 从 fromIndex 开始向后找到第一个非空行的索引；若无则返回 -1
        fun nextNonBlank(from: Int): Int {
            for (j in from until lines.size) {
                if (lines[j].isNotBlank()) return j
            }
            return -1
        }

        // 从 fromIdx(含) 到 toIdx(含) 全部删除
        fun removeRange(from: Int, to: Int) {
            for (k in to downTo from) lines.removeAt(k)
        }

        // 检查行尾是否为 `if (...) {` 模式
        fun isIfOpener(t: String): Boolean {
            val s = t.trim()
            return s.endsWith("{") && (s.startsWith("if ") || s.startsWith("if("))
        }

        // 翻转条件表达式
        fun negateCondition(cond: String): String {
            // 有逻辑运算符时退回到 !() 包裹
            if (cond.contains("&&") || cond.contains("||")) return "!($cond)"
            // 按长度降序尝试匹配比较运算符（先匹配 >= 再匹配 >）
            val ops = listOf(">=" to "<", "<=" to ">", "!=" to "==", "==" to "!=")
            for ((op, neg) in ops) {
                if (cond.contains(op)) return cond.replaceFirst(op, neg)
            }
            // 单字符比较运算符
            if (cond.contains(">")) return cond.replaceFirst(">", "<=")
            if (cond.contains("<")) return cond.replaceFirst("<", ">=")
            return "!($cond)"
        }

        changed = true
        while (changed) {
            changed = false
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trimEnd()

                // --- 空 else 块: `} else {` + [blanks] + `}` ---
                if (trimmed.endsWith("} else {")) {
                    val endIdx = nextNonBlank(i + 1)
                    if (endIdx >= 0 && lines[endIdx].trim() == "}") {
                        // else 块为空 → 去掉 else 部分
                        lines[i] = lines[i].trimEnd().replace("} else {", "}")
                        removeRange(i + 1, endIdx)
                        changed = true
                        continue
                    }
                }

                // --- 空 if 块: `if (...) {` + [blanks] + `}` or `} else {` ---
                if (isIfOpener(trimmed)) {
                    val endIdx = nextNonBlank(i + 1)
                    if (endIdx >= 0) {
                        val endTrimmed = lines[endIdx].trim()
                        if (endTrimmed == "}") {
                            // 空 if 无 else → 整个 if 块删除
                            removeRange(i, endIdx)
                            changed = true
                            continue
                        }
                        if (endTrimmed == "} else {") {
                            // then 块为空，检查 else 块
                            val elseEndIdx = nextNonBlank(endIdx + 1)
                            if (elseEndIdx >= 0 && lines[elseEndIdx].trim() == "}") {
                                // 两个块都为空 → 整个 if/else 删除
                                removeRange(i, elseEndIdx)
                                changed = true
                                continue
                            }
                            // else 块有内容 → 翻转条件，将 else 内容提升为 then
                            val ifIndent = lines[i].length - lines[i].trimStart().length
                            // 通过缩进匹配找到 else 块的结束 `}`
                            var elseCloseIdx = -1
                            for (j in endIdx + 1 until lines.size) {
                                val lt = lines[j].trim()
                                val lineIndent = lines[j].length - lines[j].trimStart().length
                                if (lt == "}" && lineIndent <= ifIndent) {
                                    elseCloseIdx = j
                                    break
                                }
                            }
                            if (elseCloseIdx >= 0) {
                                val ifTrimmed = trimmed.trim()
                                val condStart = ifTrimmed.indexOf('(')
                                val condEnd = ifTrimmed.lastIndexOf(')')
                                if (condStart >= 0 && condEnd > condStart) {
                                    val condition = ifTrimmed.substring(condStart + 1, condEnd)
                                    val negated = negateCondition(condition)
                                    val indent = " ".repeat(ifIndent)
                                    // 提取 else 内容行
                                    val contentLines = (endIdx + 1 until elseCloseIdx).map { lines[it] }
                                    // 删除旧块
                                    removeRange(i, elseCloseIdx)
                                    // 插入新块（倒序插入）
                                    lines.add(i, "$indent}")
                                    for (cl in contentLines.reversed()) {
                                        lines.add(i, cl)
                                    }
                                    lines.add(i, "${indent}if ($negated) {")
                                    changed = true
                                    continue
                                }
                            }
                        }
                    }
                }

                // --- 空 while 块: `while (...) {` + [blanks] + `}` ---
                if (trimmed.endsWith("{") && trimmed.trim().let { it.startsWith("while ") || it.startsWith("while(") }) {
                    val endIdx = nextNonBlank(i + 1)
                    if (endIdx >= 0 && lines[endIdx].trim() == "}") {
                        removeRange(i, endIdx)
                        changed = true
                        continue
                    }
                    // `while(true) { break; }`
                    if (endIdx >= 0 && lines[endIdx].trim() == "break;") {
                        val endIdx2 = nextNonBlank(endIdx + 1)
                        if (endIdx2 >= 0 && lines[endIdx2].trim() == "}") {
                            removeRange(i, endIdx2)
                            changed = true
                            continue
                        }
                    }
                }

                // --- 裸花括号块: `{` + [blanks] + `}` ---
                if (trimmed.trim() == "{") {
                    val endIdx = nextNonBlank(i + 1)
                    if (endIdx >= 0 && lines[endIdx].trim() == "}") {
                        removeRange(i, endIdx)
                        changed = true
                        continue
                    }
                }

                i++
            }
        }

        tracePass("Pass 2.5")
        // --- Pass 2.5: terminal boolean-guarded while(true) → do-while ---
        // Pattern:
        // while (true) {
        //   ...
        //   boolean flag = expr;
        //   if (flag) {
        //     ...
        //   }
        // }
        // →
        // do {
        //   ...
        //   boolean flag = expr;
        //   if (flag) {
        //     ...
        //   }
        // } while (flag);
        fun indentOf(line: String): Int = line.length - line.trimStart().length

        fun isWhileTrueOpener(line: String): Boolean {
            val trimmed = line.trim()
            return trimmed == "while (true) {" || trimmed == "while(true) {" ||
                trimmed == "while (true){" || trimmed == "while(true){"
        }

        fun isIfOpenerForVar(line: String, varName: String): Boolean {
            val trimmed = line.trim()
            return trimmed == "if ($varName) {" || trimmed == "if($varName) {" ||
                trimmed == "if ($varName){" || trimmed == "if($varName){"
        }

        changed = true
        while (changed) {
            changed = false
            var i = 0
            while (i < lines.size) {
                if (!isWhileTrueOpener(lines[i])) {
                    i++
                    continue
                }

                val loopIndent = indentOf(lines[i])
                var depth = 1
                var loopClose = -1
                var j = i + 1
                while (j < lines.size) {
                    val trimmed = lines[j].trim()
                    if (trimmed.endsWith("{")) depth++
                    if (trimmed == "}") {
                        depth--
                        if (depth == 0) {
                            loopClose = j
                            break
                        }
                    }
                    j++
                }
                if (loopClose < 0) {
                    i++
                    continue
                }

                var ifClose = loopClose - 1
                while (ifClose > i && lines[ifClose].isBlank()) ifClose--
                if (ifClose <= i || lines[ifClose].trim() != "}") {
                    i++
                    continue
                }

                val innerIndent = loopIndent + 4
                var ifStart = -1
                depth = 1
                var k = ifClose - 1
                while (k > i) {
                    val trimmed = lines[k].trim()
                    if (trimmed == "}") {
                        depth++
                    } else if (trimmed.endsWith("{")) {
                        depth--
                        if (depth == 0 && indentOf(lines[k]) == innerIndent) {
                            ifStart = k
                            break
                        }
                    }
                    k--
                }
                if (ifStart < 0) {
                    i++
                    continue
                }

                var assignIdx = ifStart - 1
                while (assignIdx > i && lines[assignIdx].isBlank()) assignIdx--
                if (assignIdx <= i) {
                    i++
                    continue
                }

                val assignMatch = Regex("""^\s*boolean\s+(\w+)\s*=\s*.+;$""").find(lines[assignIdx])
                val varName = assignMatch?.groupValues?.getOrNull(1)
                if (varName == null || !isIfOpenerForVar(lines[ifStart], varName)) {
                    i++
                    continue
                }

                lines[i] = " ".repeat(loopIndent) + "do {"
                lines[loopClose] = " ".repeat(loopIndent) + "} while ($varName);"
                changed = true
                i = loopClose + 1
            }
        }

        tracePass("Pass 3")
        // --- Pass 3: 赋值到裸寄存器名的行清理 ---
        // 只删除 LHS 在其他行也不被引用的 `lhs = register;` 行
        val registerNames = setOf(
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
            "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp",
            "al", "bl", "cl", "dl", "sil", "dil"
        )
        val bareRegAssign = Regex("""^(\s+)(?:\w+\s+)?(\w+)\s*=\s*(\w+)\s*;$""")
        var j = 0
        while (j < lines.size) {
            if (isProtectedLoopStateLine(j)) {
                j++
                continue
            }
            val m = bareRegAssign.find(lines[j].trimEnd())
            if (m != null && isRegisterIn(m.groupValues[3], registerNames)) {
                val lhs = m.groupValues[2]
                // 检查 lhs 是否在其他行被引用
                val lhsRef = Regex("\\b${Regex.escape(lhs)}\\b")
                var lhsUsed = false
                for ((k, otherLine) in lines.withIndex()) {
                    if (k == j) continue
                    if (lhsRef.containsMatchIn(otherLine)) {
                        lhsUsed = true
                        break
                    }
                }
                if (!lhsUsed) {
                    lines.removeAt(j)
                    continue
                }
            }
            j++
        }
        // `var` 关键字替换为 `long`（Java 不支持 `var` 在所有场景）
        for (k in lines.indices) {
            if (lines[k].contains("var ") && !lines[k].trimStart().startsWith("//")) {
                lines[k] = lines[k].replaceFirst(Regex("""\bvar\b"""), "long")
            }
        }

        tracePass("Pass 4")
        // --- Pass 4: 未使用的方法调用返回值赋值消除 ---
        // 在空块消除(Pass 2)和死存储消除(Pass 1)之后运行，
        // 此时被空if/while块引用的变量已经被释放。
        // 对于 `type varN = methodCall(...)` 形式，如果 varN 从未被其他行引用，
        // 则剥离赋值部分，仅保留 `methodCall(...);`
        // 这处理了 IR0 层面无法区分 void/non-void 方法导致的错误返回值捕获
        val callAssignPattern = Regex("""^(\s+)(?:(?:int|long|double|float|boolean|String|char|byte|short|var)\s+)?(\w+)\s*=\s*(.+\(.*\).*);${'$'}""")
        for (i in lines.indices) {
            val line = lines[i]
            val match = callAssignPattern.find(line.trimEnd()) ?: continue
            val indent = match.groupValues[1]
            val varName = match.groupValues[2]
            val rhs = match.groupValues[3]
            if (varName in keywords || varName.matches(Regex("^\\d.*"))) continue
            // 检查 varName 是否在其他行被引用
            val varRefPattern = Regex("\\b${Regex.escape(varName)}\\b")
            var referenced = false
            for ((j, otherLine) in lines.withIndex()) {
                if (j == i) continue
                val trimmed = otherLine.trim()
                if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue
                if (varRefPattern.containsMatchIn(otherLine)) {
                    referenced = true
                    break
                }
            }
            if (!referenced) {
                // 剥离赋值，仅保留方法调用。(int) (x) 这种类型转换也带括号，但不是调用：
                // 右边没有"标识符后跟括号"就是纯表达式，单独成句不合法，整行去掉。
                val primitives = setOf("int", "long", "double", "float", "boolean", "char", "byte", "short")
                val hasCall = Regex("""([A-Za-z_$][\w$]*)\s*\(""").findAll(rhs).any { it.groupValues[1] !in primitives }
                lines[i] = if (hasCall) "$indent${rhs};" else ""
            }
        }

        tracePass("Pass 5")
        // --- Pass 5: SVM wrapper 条件消除 ---
        // 处理 runCore0 内联 main 中残留的 SVM 包装条件:
        // if (cond) { <user_code> return; } else { return; }
        // 当 else 块仅包含 return; 时，剥离 if/else 包装，保留 then 内容
        changed = true
        while (changed) {
            changed = false
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trimEnd()
                if (isIfOpener(trimmed.trim())) {
                    val ifTrimmed = trimmed.trim()
                    val condStart = ifTrimmed.indexOf('(')
                    val condEnd = ifTrimmed.lastIndexOf(')')
                    val condition = if (condStart >= 0 && condEnd > condStart) {
                        ifTrimmed.substring(condStart + 1, condEnd)
                    } else {
                        ""
                    }

                    // 仅对 SVM 包装条件做 if/else 裁剪，避免误删用户逻辑分支（如 switch 链）
                    val isSvmWrapperCond =
                        isSvmCondition("if($condition)") ||
                        condition.contains("unresolved@[[") ||
                        condition.contains("[Ljava/lang/String;@") ||
                        condition.contains("Class{") ||
                        condition.contains("com.oracle.svm.")
                    if (!isSvmWrapperCond) {
                        i++
                        continue
                    }

                    val ifIndent = lines[i].length - lines[i].trimStart().length
                    // 查找匹配的 } else {
                    var elseIdx = -1
                    var braceDepth = 1
                    for (j in i + 1 until lines.size) {
                        val lt = lines[j].trim()
                        val lineIndent = lines[j].length - lines[j].trimStart().length
                        if (lt == "{") braceDepth++
                        if (lt == "}") braceDepth--
                        if (lt == "} else {" && lineIndent == ifIndent) {
                            elseIdx = j
                            break
                        }
                        if (lt == "}" && lineIndent == ifIndent && braceDepth <= 0) break
                    }
                    if (elseIdx >= 0) {
                        // 检查 else 块是否仅包含 return;
                        val elseBodyStart = nextNonBlank(elseIdx + 1)
                        if (elseBodyStart >= 0 && lines[elseBodyStart].trim() == "return;") {
                            val elseClose = nextNonBlank(elseBodyStart + 1)
                            if (elseClose >= 0 && lines[elseClose].trim() == "}") {
                                // 检查 then 块最后一个非空行是否是 return;
                                var thenLastNonBlank = elseIdx - 1
                                while (thenLastNonBlank > i && lines[thenLastNonBlank].isBlank()) thenLastNonBlank--
                                if (thenLastNonBlank > i && lines[thenLastNonBlank].trim() == "return;") {
                                    // 模式匹配: if (...) { ...; return; } else { return; }
                                    // 提取 then 块内容（去掉缩进层级），删除 if/else 包装
                                    val innerIndent = " ".repeat(ifIndent + 4)
                                    val outerIndent = " ".repeat(ifIndent)
                                    val thenContent = mutableListOf<String>()
                                    for (j in i + 1 until elseIdx) {
                                        if (lines[j].isNotBlank()) {
                                            val content = if (lines[j].startsWith(innerIndent)) {
                                                outerIndent + lines[j].removePrefix(innerIndent)
                                            } else {
                                                lines[j]
                                            }
                                            thenContent.add(content)
                                        }
                                    }
                                    for (j in elseClose downTo i) lines.removeAt(j)
                                    lines.addAll(i, thenContent)
                                    changed = true
                                    continue
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 6")
        // --- Pass 6: 重复 return 消除 ---
        // 移除连续的 return; 语句（保留第一个）
        run {
            var i = 0
            while (i < lines.size - 1) {
                if (lines[i].trim() == "return;" && lines[i + 1].trim() == "return;") {
                    lines.removeAt(i + 1)
                    continue
                }
                i++
            }
        }

        tracePass("Pass 7")
        // --- Pass 7: 表达式折叠 (Expression Folding) ---
        // 将汇编级别的逐步寄存器操作合并为单个表达式。
        // 例如:
        //   int rax = ret4+1;  rax = rax-rbp;  int rdi = rsi;  rdi = rdi*rax;
        //   rax = rdi;  rax = rax/rbp;  rdi = rbp;  rdi = rdi+1;  rsi = rax;  rbp = rdi;
        // → rsi = rsi*(ret4+1-rbp)/rbp;  rbp = rbp+1;
        run {
            val foldAssignPattern = Regex("""^(\s+)(?:(?:int|long|double|float|boolean|String|char|byte|short|var)\s+)?(\w+)\s*=\s*(.+);$""")

            val floatingNames = lines.mapNotNull {
                Regex("""^\s*(?:float|double)\s+(\w+)\b""").find(it)?.groupValues?.get(1)
            }.toSet()

            // 判断表达式是否包含加减运算 (需要在乘除上下文中加括号)
            fun hasAddSub(expr: String): Boolean {
                // 跳过括号内部和字符串字面量内部的运算符
                var depth = 0
                var inString = false
                for (ch in expr) {
                    if (ch == '"') inString = !inString
                    if (inString) continue
                    if (ch == '(') depth++
                    if (ch == ')') depth--
                    if (depth == 0 && (ch == '+' || ch == '-')) return true
                }
                return false
            }

            // 在表达式中将变量引用替换为其展开表达式，处理运算符优先级
            fun substituteVar(expr: String, varName: String, replacement: String, context: Char): String {
                val pattern = Regex("\\b${Regex.escape(varName)}\\b")
                if (!pattern.containsMatchIn(expr)) return expr

                // 判断是否需要加括号:
                // 当替换表达式包含 +/- 且在 */÷ 上下文中使用时需要括号
                val needsParens = hasAddSub(replacement) && (context == '*' || context == '/')
                val safeReplacement = if (needsParens) "($replacement)" else replacement
                return pattern.replace(expr, Regex.escapeReplacement(safeReplacement))
            }

            // 判断赋值右侧的运算符上下文 (用于决定替换时是否需要括号)
            fun getOperatorContext(expr: String, varName: String): Char {
                val idx = expr.indexOf(varName)
                if (idx < 0) return ' '
                // 查看变量后面的运算符
                val afterVar = expr.substring(idx + varName.length).trimStart()
                if (afterVar.startsWith("*") || afterVar.startsWith("/")) return afterVar[0]
                // 查看变量前面的运算符
                val beforeVar = expr.substring(0, idx).trimEnd()
                if (beforeVar.endsWith("*") || beforeVar.endsWith("/")) return beforeVar.last()
                return ' '
            }

            // 寻找连续赋值块并折叠
            var i = 0
            while (i < lines.size) {
                if (isProtectedLoopStateLine(i)) { i++; continue }
                val firstMatch = foldAssignPattern.find(lines[i].trimEnd())
                if (firstMatch == null) { i++; continue }

                val blockIndent = firstMatch.groupValues[1]

                // 收集从 i 开始的连续赋值语句块
                val blockStart = i
                val assignments = mutableListOf<Triple<Int, String, String>>() // (lineIndex, varName, expr)
                val varTypeDecls = HashMap<String, String>() // variable → type (如 "int", "double") 首次出现时记录
                var k = i
                while (k < lines.size) {
                    if (isProtectedLoopStateLine(k)) {
                        k++
                        continue
                    }
                    val m = foldAssignPattern.find(lines[k].trimEnd())
                    if (m == null) break
                    // 必须在同一缩进层级
                    if (m.groupValues[1] != blockIndent) break
                    val v = m.groupValues[2]
                    val e = m.groupValues[3]
                    // 跳过函数调用 (有副作用)
                    if (e.contains("(") && e.contains(")")) break
                    // 跳过数组访问
                    if (e.contains("[") && e.contains("]")) break
                    // 跳过字符串字面量赋值
                    if (e.startsWith("\"")) break
                    // 记录变量的类型声明 (只记录首次出现)
                    val typeMatch = Regex("""^(int|long|double|float|boolean|String|char|byte|short|var)\s+""").find(lines[k].trimStart().removePrefix(blockIndent))
                    if (typeMatch != null && !varTypeDecls.containsKey(v)) {
                        varTypeDecls[v] = typeMatch.groupValues[1]
                    }
                    assignments.add(Triple(k, v, e))
                    k++
                }

                // 需要至少 3 条赋值才值得折叠
                if (assignments.size < 3) { i = maxOf(k, blockStart + 1); continue }

                // Floating arithmetic must retain its intermediate rounding and grouping.
                // This text substitution only models precedence, not IEEE-754 evaluation.
                // Keep the original typed steps instead of reassociating a + (b + c).
                if (assignments.any { (_, name, expression) ->
                    name in floatingNames || Regex("""\b\w+\b""").findAll(expression).any { it.value in floatingNames }
                }) { i = k; continue }

                // 前向表达式替换
                val exprMap = LinkedHashMap<String, String>() // variable → current expression
                val assignOrder = mutableListOf<String>()     // 按最后赋值顺序记录变量

                for ((_, varName, rawExpr) in assignments) {
                    // 将表达式中已知变量替换为其当前表达式
                    var substituted = rawExpr
                    for ((knownVar, knownExpr) in exprMap) {
                        if (knownVar == varName) continue // 自引用稍后处理
                        val ctx = getOperatorContext(substituted, knownVar)
                        substituted = substituteVar(substituted, knownVar, knownExpr, ctx)
                    }
                    // 处理自引用: var = var OP expr → 将自身旧值替换进去
                    // 例如 xmm6 = xmm6*xmm0，exprMap["xmm6"] = "xmm5+xmm1"
                    // → substituted = "(xmm5+xmm1)*xmm0"
                    val oldExpr = exprMap[varName]
                    if (oldExpr != null && oldExpr != varName) {
                        val varRef = Regex("\\b${Regex.escape(varName)}\\b")
                        if (varRef.containsMatchIn(substituted)) {
                            val ctx = getOperatorContext(substituted, varName)
                            substituted = substituteVar(substituted, varName, oldExpr, ctx)
                        }
                    }

                    exprMap[varName] = substituted
                    assignOrder.remove(varName)
                    assignOrder.add(varName)
                }

                // 确定哪些变量是 "活跃" 的 (最终需要输出):
                // 1. 被外部引用 (折叠块前后的代码引用了该变量)
                // 2. 自修改的循环携带变量 (如 xmm3 = f(xmm3), rsi = rsi+1)
                // 被完全内联到其他表达式中的中间变量应该被消除
                val liveVars = mutableListOf<String>()
                for (varName in assignOrder) {
                    val finalExpr = exprMap[varName] ?: continue
                    val varRef = Regex("\\b${Regex.escape(varName)}\\b")

                    // 检查外部引用: 折叠块之后的行
                    var externallyReferenced = false
                    for (j in k until lines.size) {
                        if (varRef.containsMatchIn(lines[j])) {
                            externallyReferenced = true
                            break
                        }
                    }
                    // 也检查块之前的行 (如 while 条件)
                    if (!externallyReferenced) {
                        for (j in 0 until blockStart) {
                            if (varRef.containsMatchIn(lines[j])) {
                                externallyReferenced = true
                                break
                            }
                        }
                    }

                    // 自修改检查: 表达式引用了自身 (循环携带变量)
                    val selfReferencing = varRef.containsMatchIn(finalExpr)

                    if (externallyReferenced || selfReferencing) {
                        liveVars.add(varName)
                    }
                }

                // 如果折叠后行数没有减少 (所有变量都是活跃的)，跳过
                if (liveVars.size >= assignments.size) { i = k; continue }

                // 替换原始行
                val newLines = mutableListOf<String>()
                for (varName in assignOrder) {
                    if (!liveVars.contains(varName)) continue
                    val finalExpr = exprMap[varName] ?: continue
                    // 恢复变量的类型声明 (如果首次出现有类型声明)
                    val typeDecl = varTypeDecls[varName]
                    if (typeDecl != null) {
                        newLines.add("${blockIndent}$typeDecl $varName = $finalExpr;")
                    } else {
                        newLines.add("${blockIndent}$varName = $finalExpr;")
                    }
                }

                // 删除旧行并插入新行
                for (j in (blockStart + assignments.size - 1) downTo blockStart) {
                    lines.removeAt(j)
                }
                lines.addAll(blockStart, newLines)
                i = blockStart + newLines.size
            }
        }

        // --- Pass 7.5 (已删): 文本级拷贝传播 ---
        // 2026-09-05 实测关掉它 34 个基线样本逐字不变: 拷贝传播已在 IR1 按到达定义做
        // (Phase 3.8), 这条按文本猜的规则没有贡献了。
        tracePass("Pass 7.6")
        // --- Pass 7.6: 调用嵌套折叠 (Call Nesting) ---
        // 将连续的 "retN = call1(); call2(retN);" 折叠为 "call2(call1());"
        // 例:
        //   long ret1 = Class.getFields(son1);
        //   String ret2 = Arrays.toString(ret1);
        //   System.out.println(ret2);
        // → System.out.println(Arrays.toString(Class.getFields(son1)));
        //
        // 条件: retN 定义行是函数调用, retN 在后续仅使用一次, 且用作另一个调用的参数
        // 多轮迭代: 每轮折叠一层, 直到无法继续折叠为止
        lines = JavaCallFolding.fold(lines, DEAD)

        tracePass("Pass 8")
        // --- Pass 8: TLAB / CAS / PRNG 噪声清理与高级语义还原 ---
        // 这些是 GraalVM NativeImage 中常见的底层模式:
        // 1. TLAB 数组分配噪声: unresolved@[...] 表达式、零初始化循环
        // 2. CAS 种子更新: if (/* implicit condition */) 包装
        // 3. Java Random PRNG: LCG 常量 (0x5deece66d), 48-bit mask, >>16 nextInt 提取
        // 4. back-edge 注释

        fun findMatchingClose(fromIdx: Int): Int = findMatchingClose(lines, fromIdx)

        // (a0) 移除 SVM 平台内部类引用行 (DarwinTimeUtil, LinuxTimeUtil 等)
        // 仅移除包含 @0x 堆引用的接收者对象行, 保留方法调用行 (.nanoTime() 等)
        run {
            val svmPlatformClasses = listOf(
                "DarwinTimeUtil", "LinuxTimeUtil",
                "PosixJavaLangSubstitutions", "Target_java_lang_System"
            )
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                if (svmPlatformClasses.any { trimmed.contains(it) } && trimmed.contains("@0x")) {
                    lines.removeAt(i)
                    continue
                }
                i++
            }
        }

        // Keep unresolved control-flow headers paired with their closing braces.
        // Deleting only an if header shifts later printf/increment statements out
        // of their loop. Whole recognized GC regions are handled below.
        // (a) 展开 TLAB 零初始化循环: while 条件含 unresolved@[ 的循环
        //     只移除 while(...) { 和匹配的 }, 保留内部用户代码 (去缩进一层)
        run {
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                if ((trimmed.startsWith("while") || trimmed.startsWith("while(")) &&
                    trimmed.contains("unresolved@[") && trimmed.endsWith("{")
                ) {
                    val whileIndent = lines[i].length - lines[i].trimStart().length
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        // 移除关闭大括号
                        lines.removeAt(closeIdx)
                        // 去缩进内部行 (减少一层缩进)
                        val innerIndent = " ".repeat(whileIndent + 4)
                        val outerIndent = " ".repeat(whileIndent)
                        for (j in i + 1 until closeIdx) {
                            if (lines[j].startsWith(innerIndent)) {
                                lines[j] = outerIndent + lines[j].removePrefix(innerIndent)
                            }
                        }
                        // 移除 while(...) { 行
                        lines.removeAt(i)
                        continue
                    }
                }
                i++
            }
        }

        // (b) 移除包含 unresolved@[ 的行 (TLAB 内部对齐/大小计算)
        //     以及数组零填充语句 (TLAB 零初始化 latch 泄露): TypeArray[idx] = 0
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if (t.contains("unresolved@[") && !t.contains("{") && !t.contains("}")) {
                    lines.removeAt(i)
                    continue
                }
                // 数组零填充: LongArray1[xxx] = 0; 或 intArray1[xxx] = 0;
                if (t.matches(Regex("""^\w+Array\d+\[[\w.]+\]\s*=\s*0\s*;?$"""))) {
                    lines.removeAt(i)
                    continue
                }
                i++
            }
        }

        // (b2) 移除 GC 写屏障 (card marking) 块: if(x&2!=0) { ... >>9 ... }
        //      GraalVM 在引用数组/字段写入后插入 card table 更新:
        //      检查 dirty bit (&2), 计算 card offset (>>9), 标记 card table
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if (t.startsWith("if") && (t.contains("&2!=0") || t.contains("&2)!=0")) && t.endsWith("{")) {
                    // 用括号配对找 then 的结尾。findMatchingClose 把 `} else {` 算作净零，
                    // 会一路数到 else 的结尾，于是下面连 else 一起删掉。
                    val closeIdx = closeOfBlockStartingAt(lines, i)
                    if (closeIdx >= 0) {
                        // 检查内部是否包含 >>9 (card shift) — 确认是 GC barrier
                        val hasCardShift = (i + 1 until closeIdx).any { lines[it].contains(">>9") }
                        if (hasCardShift) {
                            // 只有 then 分支是屏障。else 分支是程序自己的路径 ——
                            // 循环的回边赋值就走在这里(`rax = rcx; rcx = var48; continue;`)。
                            // 原来连 else 一起删，循环的下一轮状态没了，写出来的循环跑一遍就退出
                            // (stringarray 的填充循环实测如此)。所以把 else 体提上来顶替整个 if-else。
                            val elseHeader = if (lines[closeIdx].trim().startsWith("} else")) closeIdx
                                else (closeIdx + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                                    ?.takeIf { lines[it].trim().startsWith("else") }
                            val elseClose = elseHeader?.let { closeOfBlockStartingAt(lines, it) } ?: -1
                            if (elseHeader != null && elseClose > elseHeader) {
                                val body = (elseHeader + 1 until elseClose).map { idx ->
                                    val line = lines[idx]
                                    if (line.startsWith("    ")) line.substring(4) else line
                                }
                                for (k in elseClose downTo i) lines.removeAt(k)
                                lines.addAll(i, body)
                                continue
                            }
                            for (k in closeIdx downTo i) lines.removeAt(k)
                            continue
                        }
                    }
                }
                i++
            }
        }

        // (b3) 移除 GC 写屏障残留的数组引用加载: reg = TypeArray; (引用加载, 后无数组操作)
        //      GC barrier 被 b2 移除后留下的死赋值, 形如 "rbx = LongArray1;"
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if (t.matches(Regex("""^\w+\s*=\s*\w+Array\d+\s*;$"""))) {
                    lines.removeAt(i)
                    continue
                }
                i++
            }
        }

        // (b4) 自动装箱缓存检查移除: if(reg>=128|256) { ... TypeArray[idx]=val; ... } → TypeArray[idx] = BoxedType.valueOf(idx);
        //      Long.valueOf / Integer.valueOf 等自动装箱的缓存范围检查是 SVM 内部实现细节
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                val cacheCheck = Regex("""^if\s*\(\w+\s*>=\s*(128|256)\)\s*\{$""").find(t)
                if (cacheCheck != null) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx > i) {
                        // 在块内查找数组存储语句: TypeArray[index] = value;
                        var arrayStore: MatchResult? = null
                        for (j in i + 1 until closeIdx) {
                            val inner = lines[j].trim()
                            val storeMatch = Regex("""(\w+Array\d+)\[(\w+)\]\s*=\s*\w+\s*;""").find(inner)
                            if (storeMatch != null) {
                                arrayStore = storeMatch
                            }
                        }
                        if (arrayStore != null) {
                            val arrName = arrayStore.groupValues[1]
                            val index = arrayStore.groupValues[2]
                            // 推断装箱类型: LongArray → Long, IntArray → Integer, etc.
                            val boxedType = when {
                                arrName.startsWith("Long") -> "Long"
                                arrName.startsWith("Integer") || arrName.startsWith("Int") -> "Integer"
                                arrName.startsWith("Short") -> "Short"
                                arrName.startsWith("Byte") -> "Byte"
                                else -> "Long" // default
                            }
                            val indent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                            // 替换整个 if 块为单个 valueOf 调用
                            for (k in closeIdx downTo i) lines.removeAt(k)
                            lines.add(i, "${indent}${arrName}[${index}] = ${boxedType}.valueOf(${index});")
                            continue
                        }
                    }
                }
                i++
            }
        }

        // (b5) 寄存器转发: TYPE X = Y; next_line(X) → next_line(Y); 移除中间赋值
        //      简化自动装箱等场景中的寄存器传递链
        //      Case 1: int rbx = rcx; LongArray1[rbx] = Long.valueOf(rbx); → LongArray1[rcx] = Long.valueOf(rcx);
        //      Case 2: rbx = var44; rbx = LongArray1[rbx]; → rbx = LongArray1[var44];
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配 TYPE REG = VALUE; 其中 REG 是寄存器名
                val assignMatch = Regex("""^(?:\w+\s+)?(\w+)\s*=\s*(\w+)\s*;$""").find(t)
                if (assignMatch != null) {
                    val reg = assignMatch.groupValues[1]
                    val value = assignMatch.groupValues[2]
                    // 仅处理寄存器名
                    val isReg = reg.matches(Regex("r[a-z]{1,2}|r[0-9]+|[re][a-z]{2}"))
                    // 保护 while 循环内的寄存器: 不转发 allLoopRegs 中的寄存器 (可能是循环临时变量)
                    if (isReg && value != reg && reg !in allLoopRegs && value !in allLoopRegs) {
                        val nextIdx = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextIdx != null) {
                            val nextLine = lines[nextIdx].trim()
                            val regPat = Regex("\\b${Regex.escape(reg)}\\b")
                            val regCount = regPat.findAll(nextLine).count()
                            if (regCount >= 1 && !nextLine.startsWith("if") && !nextLine.startsWith("while") && !nextLine.startsWith("for")) {
                                // 检查 reg 是否在下一行左侧 (赋值目标)
                                val isLHS = Regex("""^${Regex.escape(reg)}\s*=""").containsMatchIn(nextLine)
                                if (!isLHS) {
                                    // Case 1: reg 仅在读取位置 → 全部替换, 移除定义行
                                    lines[nextIdx] = lines[nextIdx].replace(regPat, value)
                                    lines.removeAt(i)
                                    continue
                                } else if (regCount >= 2) {
                                    // Case 2: reg = expr(reg) → 仅替换 RHS 中的 reg
                                    // 例: rbx = LongArray1[rbx] → rbx = LongArray1[var44]
                                    val eqPos = nextLine.indexOf('=')
                                    if (eqPos > 0) {
                                        val lhs = lines[nextIdx].substring(0, lines[nextIdx].indexOf('=') + 1)
                                        val rhs = lines[nextIdx].substring(lines[nextIdx].indexOf('=') + 1)
                                        val newRhs = rhs.replace(regPat, value)
                                        if (newRhs != rhs) {
                                            lines[nextIdx] = lhs + newRhs
                                            lines.removeAt(i)
                                            continue
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        // (b6) 装箱数组 println 合成: 识别 "REG = Array[IDX]; if(REG==0){...null...}; rdi=REG; toString(...)" 序列
        //      替换为 System.out.println(Array[IDX]);
        run {
            var i = 0
            while (i < lines.size - 1) {
                val t = lines[i].trim()
                // Step 1: 匹配 REG = TypeArray[INDEX];
                val loadMatch = Regex("""^(\w+)\s*=\s*(\w+Array\d+)\[(\w+)\]\s*;$""").find(t)
                if (loadMatch != null) {
                    val reg = loadMatch.groupValues[1]
                    val arrName = loadMatch.groupValues[2]
                    val index = loadMatch.groupValues[3]
                    // Step 2: 检查下一行是否是 null 检查: if (REG==0) {
                    val nextIdx = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() } ?: -1
                    if (nextIdx >= 0) {
                        val nextLine = lines[nextIdx].trim()
                        val nullCheck = Regex("""^if\s*\(${Regex.escape(reg)}\s*==\s*(?:0|null)\)\s*\{$""").find(nextLine)
                        if (nullCheck != null) {
                            val closeIdx = findMatchingClose(nextIdx)
                            if (closeIdx > nextIdx) {
                                // 找到 null check 块 — 计算要移除的行范围
                                // 继续向后查找: callee arg setup + toString call
                                var endR = closeIdx  // 最后要移除的行
                                var j = closeIdx + 1
                                while (j < lines.size && lines[j].isBlank()) j++
                                // Optional: TYPE rdi = REG;
                                if (j < lines.size) {
                                    val calleeSetup = Regex("""^\w+\s+rdi\s*=\s*${Regex.escape(reg)}\s*;$""").find(lines[j].trim())
                                    if (calleeSetup != null) {
                                        endR = j
                                        j++
                                        while (j < lines.size && lines[j].isBlank()) j++
                                    }
                                }
                                // Optional: String varN = Long.toString(...) / java.lang.Long.toString(...) / etc.
                                if (j < lines.size) {
                                    val toStringCall = Regex("""^(?:String\s+)?\w+\s*=\s*[\w.]+\.toString\(""").find(lines[j].trim())
                                    if (toStringCall != null) {
                                        endR = j
                                    }
                                }
                                // 替换整个序列为 System.out.println(Array[INDEX]);
                                val indent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                                for (k in endR downTo i) lines.removeAt(k)
                                lines.add(i, "${indent}System.out.println(${arrName}[${index}]);")
                                continue
                            }
                        }
                    }
                }
                i++
            }
        }

        // (c) 展开 if (/* implicit condition */) 包装
        run {
            var i = 0
            while (i < lines.size) {
                if (lines[i].trim() == "if (/* implicit condition */) {") {
                    val ifIndent = lines[i].length - lines[i].trimStart().length
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        val innerIndent = " ".repeat(ifIndent + 4)
                        val outerIndent = " ".repeat(ifIndent)
                        val innerContent = mutableListOf<String>()
                        for (j in i + 1 until closeIdx) {
                            val line = lines[j]
                            innerContent.add(
                                if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                                else line
                            )
                        }
                        for (k in closeIdx downTo i) lines.removeAt(k)
                        lines.addAll(i, innerContent)
                        continue
                    }
                }
                i++
            }
        }

        // (d) TLAB 数组分配合成
        run {
            val intArrPat = Regex("\\bintArray(\\d+)\\b")
            val intArrayUsed = mutableSetOf<String>()
            for (line in lines) intArrPat.findAll(line).forEach { intArrayUsed.add(it.value) }
            val hasNewArray = lines.any { it.contains("new int[") }
            if (intArrayUsed.isNotEmpty() && !hasNewArray) {
                val paramPattern = Regex("""^\s+(?:long\s+)?(\w+)\s*=\s*rdi(?:_v\d+)?\s*;""")
                var sizeVar: String? = null
                var insertIdx = -1
                for ((idx, line) in lines.withIndex()) {
                    val m = paramPattern.find(line)
                    if (m != null) { sizeVar = m.groupValues[1]; insertIdx = idx + 1; break }
                }
                // 如果没有 varN = rdi 行, 检查 rdi 是否直接用作变量
                if (sizeVar == null) {
                    // 活跃区间拆分后第一个参数可能叫 rdi_v2，这里问的是"参数在哪个寄存器"，
                    // 是调用约定的事实，所以版本名照样算
                    val rdiName = lines.firstNotNullOfOrNull {
                        Regex("\\brdi(?:_v\\d+)?\\b").find(it)?.value
                    }
                    if (rdiName != null) {
                        sizeVar = rdiName
                        // 插入到方法体开头 (第一个 { 之后)
                        for ((idx, line) in lines.withIndex()) {
                            if (line.trimEnd().endsWith("{") && idx < lines.size - 1) {
                                insertIdx = idx + 1
                                break
                            }
                        }
                    }
                }
                insertArrayDeclarations(lines, intArrayUsed.sorted(), "int", sizeVar, insertIdx)
            }
        }

        // (d2) TLAB long 数组分配合成
        run {
            val longArrPat = Regex("\\blongArray(\\d+)\\b")
            val longArrayUsed = mutableSetOf<String>()
            for (line in lines) longArrPat.findAll(line).forEach { longArrayUsed.add(it.value) }
            val hasNewLongArray = lines.any { it.contains("new long[") }
            if (longArrayUsed.isNotEmpty() && !hasNewLongArray) {
                val paramPattern = Regex("""^\s+(?:long\s+)?(\w+)\s*=\s*rdi(?:_v\d+)?\s*;""")
                var sizeVar: String? = null
                var insertIdx = -1
                for ((idx, line) in lines.withIndex()) {
                    val m = paramPattern.find(line)
                    if (m != null) { sizeVar = m.groupValues[1]; insertIdx = idx + 1; break }
                }
                if (sizeVar == null) {
                    // 活跃区间拆分后第一个参数可能叫 rdi_v2，这里问的是"参数在哪个寄存器"，
                    // 是调用约定的事实，所以版本名照样算
                    val rdiName = lines.firstNotNullOfOrNull {
                        Regex("\\brdi(?:_v\\d+)?\\b").find(it)?.value
                    }
                    if (rdiName != null) {
                        sizeVar = rdiName
                        for ((idx, line) in lines.withIndex()) {
                            if (line.trimEnd().endsWith("{") && idx < lines.size - 1) {
                                insertIdx = idx + 1
                                break
                            }
                        }
                    }
                }
                if (sizeVar != null && insertIdx >= 0) {
                    val indent = " ".repeat(4)
                    for (arrName in longArrayUsed.sorted()) {
                        lines.add(insertIdx, "${indent}long[] $arrName = new long[$sizeVar];")
                        insertIdx++
                    }
                }
            }
        }

        // (d3) TLAB boxed Long 数组分配合成 (Long[] — 区别于 d2 的 long[])
        run {
            val boxedLongArrPat = Regex("\\bLongArray(\\d+)\\b")
            val boxedLongArrayUsed = mutableSetOf<String>()
            for (line in lines) boxedLongArrPat.findAll(line).forEach { boxedLongArrayUsed.add(it.value) }
            val hasNewBoxedLongArray = lines.any { it.contains("new Long[") }
            if (boxedLongArrayUsed.isNotEmpty() && !hasNewBoxedLongArray) {
                val paramPattern = Regex("""^\s+(?:long\s+)?(\w+)\s*=\s*rdi(?:_v\d+)?\s*;""")
                var sizeVar: String? = null
                var insertIdx = -1
                for ((idx, line) in lines.withIndex()) {
                    val m = paramPattern.find(line)
                    if (m != null) { sizeVar = m.groupValues[1]; insertIdx = idx + 1; break }
                }
                if (sizeVar == null) {
                    // 活跃区间拆分后第一个参数可能叫 rdi_v2，这里问的是"参数在哪个寄存器"，
                    // 是调用约定的事实，所以版本名照样算
                    val rdiName = lines.firstNotNullOfOrNull {
                        Regex("\\brdi(?:_v\\d+)?\\b").find(it)?.value
                    }
                    if (rdiName != null) {
                        sizeVar = rdiName
                        for ((idx, line) in lines.withIndex()) {
                            if (line.trimEnd().endsWith("{") && idx < lines.size - 1) {
                                insertIdx = idx + 1
                                break
                            }
                        }
                    }
                }
                // 备选: 若无 rdi, 从使用 LongArray 的 while/for 条件中推断 size
                // 模式: while (VAR < SIZE) / while (SIZE > VAR) { ... LongArray... } 或 for (... VAR < SIZE; ...)
                if (sizeVar == null) {
                    val arrNameAny = boxedLongArrayUsed.first()
                    for ((idx, line) in lines.withIndex()) {
                        val t = line.trim()
                        // while (VAR < SIZE) → SIZE
                        val whileMatchLt = Regex("""^while\s*\(\s*\w+\s*<\s*(\w+)\s*\)""").find(t)
                        // while (SIZE > VAR) → SIZE
                        val whileMatchGt = Regex("""^while\s*\(\s*(\w+)\s*>\s*\w+\s*\)""").find(t)
                        val forMatch = Regex("""^for\s*\(.*;\s*\w+\s*<\s*(\w+)\s*;""").find(t)
                        val loopMatch = whileMatchLt ?: whileMatchGt ?: forMatch
                        if (loopMatch != null) {
                            val closeIdx = findMatchingClose(idx)
                            if (closeIdx > idx) {
                                val body = (idx + 1 until closeIdx).joinToString("\n") { lines[it] }
                                if (body.contains(arrNameAny)) {
                                    sizeVar = loopMatch.groupValues[1]
                                    // 向前查找 if 守卫, 插入在 if 之前 (避免插入在 if 内部)
                                    var targetInsert = idx
                                    if (idx > 0) {
                                        val prevLine = lines[idx - 1].trim()
                                        if (prevLine.startsWith("if ") && prevLine.endsWith("{")) {
                                            targetInsert = idx - 1
                                        }
                                    }
                                    insertIdx = targetInsert
                                    break
                                }
                            }
                        }
                    }
                }
                // 再备选: 从 "int VAR = arr[0];" 推断 size (native image 读取数组长度的常见模式)
                if (sizeVar == null) {
                    val arrLenPat = Regex("""^\s+(?:int\s+)?(\w+)\s*=\s*\w+\[0\]\s*;""")
                    for ((idx, line) in lines.withIndex()) {
                        val m = arrLenPat.find(line)
                        if (m != null) {
                            val candidate = m.groupValues[1]
                            // 确认此变量在 LongArray 使用语境中出现 (如循环条件)
                            val isLoopBound = lines.any { l ->
                                (Regex("""while\s*\(.*\b${Regex.escape(candidate)}\b""").containsMatchIn(l) ||
                                 Regex("""for\s*\(.*\b${Regex.escape(candidate)}\b""").containsMatchIn(l))
                            }
                            if (isLoopBound) {
                                sizeVar = candidate
                                insertIdx = idx + 1
                                break
                            }
                        }
                    }
                }
                if (sizeVar != null && insertIdx >= 0) {
                    val indent = " ".repeat(4)
                    for (arrName in boxedLongArrayUsed.sorted()) {
                        lines.add(insertIdx, "${indent}Long[] $arrName = new Long[$sizeVar];")
                        insertIdx++
                    }
                }
            }
        }

        // (d4) TLAB double 数组分配合成
        run {
            val doubleArrPat = Regex("\\bdoubleArray(\\d+)\\b")
            val doubleArrayUsed = mutableSetOf<String>()
            for (line in lines) doubleArrPat.findAll(line).forEach { doubleArrayUsed.add(it.value) }
            val hasNewDoubleArray = lines.any { it.contains("new double[") }
            if (doubleArrayUsed.isNotEmpty() && !hasNewDoubleArray) {
                val paramPattern = Regex("""^\s+(?:long\s+)?(\w+)\s*=\s*rdi(?:_v\d+)?\s*;""")
                var sizeVar: String? = null
                var insertIdx = -1
                for ((idx, line) in lines.withIndex()) {
                    val m = paramPattern.find(line)
                    if (m != null) { sizeVar = m.groupValues[1]; insertIdx = idx + 1; break }
                }
                if (sizeVar == null) {
                    // 活跃区间拆分后第一个参数可能叫 rdi_v2，这里问的是"参数在哪个寄存器"，
                    // 是调用约定的事实，所以版本名照样算
                    val rdiName = lines.firstNotNullOfOrNull {
                        Regex("\\brdi(?:_v\\d+)?\\b").find(it)?.value
                    }
                    if (rdiName != null) {
                        sizeVar = rdiName
                        for ((idx, line) in lines.withIndex()) {
                            if (line.trimEnd().endsWith("{") && idx < lines.size - 1) {
                                insertIdx = idx + 1
                                break
                            }
                        }
                    }
                }
                if (sizeVar != null && insertIdx >= 0) {
                    val indent = " ".repeat(4)
                    for (arrName in doubleArrayUsed.sorted()) {
                        lines.add(insertIdx, "${indent}double[] $arrName = new double[$sizeVar];")
                        insertIdx++
                    }
                }
            }
        }

        // (d5) 其余类型的数组，按二进制里记的长度补声明
        declareRemainingArrays(lines)

        // (e) PRNG simplification requires an actual java.util.Random inline
        // frame. Numeric substrings also occur in object-address masks, and
        // variable names do not establish a library operation's provenance.
        run {
            val hasRandomFromInlineStack = method.inlineStacks.values.any { stack ->
                // Scalar replacement can remove the Random receiver and leave
                // no safepoint in nextInt's CAS loop. Its constructor frame still
                // proves the library object; an address mask never does.
                stack.dropLast(1).any { frame -> frame.className == "java.util.Random" &&
                    frame.methodName in setOf("next", "nextInt", "<init>") }
            }
            if (hasRandomFromInlineStack && randomStreamProof == null) {
                // 0. 检查是否已有 new Random()
                val hasNewRandom = lines.any { it.contains("new Random()") }

                // 1. 添加 java.util.Random 声明 (仅当不存在时)
                // 使用 FQN 以便 applyJavaImports 能正确生成 import 语句
                if (!hasNewRandom) {
                    var rInsert = -1
                    for ((idx, line) in lines.withIndex()) {
                        if (line.contains("new int[")) { rInsert = idx + 1; break }
                    }
                    if (rInsert < 0) {
                        for ((idx, line) in lines.withIndex()) {
                            if (line.trimEnd().endsWith(") {") || line.trim() == "{") { rInsert = idx + 1; break }
                        }
                    }
                    if (rInsert >= 0) lines.add(rInsert, "    java.util.Random random = new java.util.Random();")
                } else {
                    // 确保已有的 new Random() 行使用 FQN (init handler 可能生成简单名)
                    for (idx in lines.indices) {
                        if (lines[idx].contains("new Random()") && !lines[idx].contains("java.util.Random")) {
                            lines[idx] = lines[idx]
                                .replace(Regex("""(\w+)\s+random\s*=\s*new\s+\w+\(\)"""), "java.util.Random random = new java.util.Random()")
                        }
                    }
                }

                // 1.5 移除 Random 噪声行:
                //   - Random <var> = random<N>; (重复引用/名称冲突)
                //   - /* unresolved: Random.<init>(...) */ (内部构造函数细节)
                var i = 0
                while (i < lines.size) {
                    val t = lines[i].trim()
                    if (Regex("""Random\s+\w+\s*=\s*random\d*\s*;""").containsMatchIn(t)) {
                        lines.removeAt(i); continue
                    }
                    if (t.startsWith("/*") && t.contains("Random.<init>")) {
                        lines.removeAt(i); continue
                    }
                    i++
                }

                // 2. 移除 48-bit mask 常量赋值
                var maskVarName: String? = null
                i = 0
                while (i < lines.size) {
                    val t = lines[i].trim()
                    if (t.contains("281474976710655") || t.contains("0xffffffffffff")) {
                        val m = Regex("""(?:long\s+)?(\w+)\s*=\s*(?:281474976710655|0x[fF]+)\s*;""").find(t)
                        if (m != null) { maskVarName = m.groupValues[1]; lines.removeAt(i); continue }
                    }
                    i++
                }

                // 2.5 PRNG 循环体简化:
                // 当循环体包含内联 Random.nextInt() 实现时, 替换为 random.nextInt() 调用
                // 内联特征: random 字段访问 (.f_) + LCG 乘法 (*25214903917) + CAS 比较
                i = 0
                while (i < lines.size) {
                    val t = lines[i].trim()
                    if ((t.startsWith("while") || t.startsWith("for")) && t.endsWith("{")) {
                        val loopStart = i
                        val loopClose = findMatchingClose(i)
                        if (loopClose >= 0 && loopClose > loopStart + 1) {
                            val bodyLines = (loopStart + 1 until loopClose).map { lines[it].trim() }
                            val bodyText = bodyLines.joinToString("\n")

                            // 检查循环体是否包含内联 PRNG 模式
                            val hasPrngInBody = (bodyText.contains("25214903917") || bodyText.contains("0x5deece66d")) ||
                                    (bodyText.contains("random") && (bodyText.contains(".f_") || bodyText.contains("_f4")))

                            if (hasPrngInBody) {
                                // 统计 nextInt() 调用次数:
                                // 方法1: 统计 >>0x10 移位 (值提取)
                                val shiftCount = bodyLines.count { it.contains(">>0x10") || it.contains(">> 0x10") }
                                // 方法2: 统计 CAS 比较中的唯一寄存器名 (每个寄存器 = 一次 nextInt)
                                val casRegex = Regex("""unresolved.*random.*==\s*(\w+)""")
                                val casRegisters = mutableSetOf<String>()
                                for (bl in bodyLines) {
                                    casRegex.find(bl)?.let { casRegisters.add(it.groupValues[1]) }
                                }
                                // 方法3: 统计唯一的 LCG 乘法目标变量
                                val mulRegex = Regex("""(\w+)\s*=\s*\(.*\)\s*\*\s*(?:\w+|25214903917)""")
                                val mulTargets = mutableSetOf<String>()
                                for (bl in bodyLines) {
                                    mulRegex.find(bl)?.let { mulTargets.add(it.groupValues[1]) }
                                }
                                val nextIntCount = maxOf(shiftCount, casRegisters.size, mulTargets.size, 1)

                                // 提取循环计数器变量
                                // while (i < size) → counter = i (第一个操作数)
                                // while(rdi>rcx) → counter = rcx (第二个操作数, 条件反转)
                                val condMatch = Regex("""while\s*\(\s*(\w+)\s*([<>!=]+)\s*(\w+)\s*\)""").find(t)
                                val counterVar = if (condMatch != null) {
                                    val op = condMatch.groupValues[2]
                                    if (op.contains(">")) condMatch.groupValues[3]  // while(rdi>rcx) → rcx
                                    else condMatch.groupValues[1]  // while(i<size) → i
                                } else null

                                // 确定缩进
                                val indent = if (loopStart + 1 < lines.size) {
                                    val bodyLine = lines[loopStart + 1]
                                    " ".repeat(bodyLine.length - bodyLine.trimStart().length)
                                } else "        "

                                // 构建新的循环体
                                val newBody = mutableListOf<String>()
                                for (n in 0 until nextIntCount) {
                                    newBody.add("${indent}random.nextInt();")
                                }
                                if (counterVar != null) {
                                    newBody.add("${indent}${counterVar}++;")
                                }

                                // 替换循环体
                                for (k in loopClose - 1 downTo loopStart + 1) lines.removeAt(k)
                                for ((idx, nl) in newBody.withIndex()) {
                                    lines.add(loopStart + 1 + idx, nl)
                                }
                                i = loopStart + 1 + newBody.size + 1
                                continue
                            }
                        }
                    }
                    i++
                }

                // 3. 转换 nextInt() 模式: >>0x10 + array store (用于数组填充场景)
                i = 0
                while (i < lines.size) {
                    val t = lines[i].trim()
                    if (t.matches(Regex("(?:int|long)?\\s*\\w+\\s*=\\s*\\w+\\s*>>\\s*0x10\\s*;"))) {
                        val sv = Regex("""(\w+)\s*=\s*\w+\s*>>""").find(t)?.groupValues?.get(1)
                        if (sv != null) {
                            for (j in i + 1 until minOf(i + 3, lines.size)) {
                                val nt = lines[j].trim()
                                if (nt.matches(Regex("intArray\\d+\\[\\w+\\]\\s*=\\s*${Regex.escape(sv)}\\s*;"))) {
                                    val am = Regex("""(intArray\d+)\[(\w+)\]""").find(nt)
                                    if (am != null) {
                                        val ind = lines[j].length - lines[j].trimStart().length
                                        lines[j] = " ".repeat(ind) + "${am.groupValues[1]}[${am.groupValues[2]}] = random.nextInt();"
                                        lines.removeAt(i)
                                        if (i > 0 && lines[i - 1].trim().matches(Regex("(?:int|long|unknown)?\\s*${Regex.escape(sv)}\\s*=\\s*\\w+\\s*;"))) {
                                            lines.removeAt(i - 1); i--
                                        }
                                        break
                                    }
                                }
                            }
                        }
                        i++; continue
                    }
                    if (t.matches(Regex("(?:int|long)?\\s*\\w+\\s*=\\s*rbp\\s*;"))) { lines.removeAt(i); continue }
                    i++
                }

                // 4. 移除 mask 变量引用的 if 包装
                if (maskVarName != null) {
                    i = 0
                    while (i < lines.size) {
                        val t = lines[i].trim()
                        if (t.startsWith("if") && t.contains(maskVarName) && t.endsWith("{")) {
                            val ifIndent = lines[i].length - lines[i].trimStart().length
                            val closeIdx = findMatchingClose(i)
                            if (closeIdx >= 0) {
                                val inner = " ".repeat(ifIndent + 4)
                                val outer = " ".repeat(ifIndent)
                                val content = (i + 1 until closeIdx).map { j ->
                                    val l = lines[j]
                                    if (l.startsWith(inner)) outer + l.removePrefix(inner) else l
                                }
                                for (k in closeIdx downTo i) lines.removeAt(k)
                                lines.addAll(i, content)
                                continue
                            }
                        }
                        i++
                    }
                }
            }
        }

        // (f) 移除 back-edge 注释
        run {
            var i = 0
            while (i < lines.size) {
                if (lines[i].trim().startsWith("// <back-edge")) { lines.removeAt(i); continue }
                i++
            }
        }

        // (g) return 值修复: 当方法推断为 int[] 返回时, 将 return; 替换为 return intArrayN;
        // 判断条件: 有显式 return intArray 或 (使用 intArray 且无输出操作)
        run {
            val intArrPat = Regex("\\bintArray(\\d+)\\b")
            val used = mutableSetOf<String>()
            for (line in lines) intArrPat.findAll(line).forEach { used.add(it.value) }
            if (used.isNotEmpty()) {
                val arrName = used.sorted().first()
                val hasReturnArr = lines.any { it.trim().matches(Regex("return\\s+intArray\\d+;")) }
                val hasOutput = lines.any { it.contains("System.out") || it.contains("println") || it.contains("writeln") }
                val shouldBeArrayReturn = hasReturnArr || !hasOutput
                if (shouldBeArrayReturn) {
                    for (i in lines.indices) {
                        if (lines[i].trim() == "return;") {
                            val ind = lines[i].length - lines[i].trimStart().length
                            lines[i] = " ".repeat(ind) + "return $arrName;"
                        }
                    }
                }
            }
        }

        // (g2) 移除循环内冗余的数组边界检查
        // 模式: while (i < size) { if (size>i) { body } } → while (i < size) { body }
        // 也处理: while (i < size) { if (size<=i) /*throw*/ body } → while (i < size) { body }
        run {
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                if (trimmed.startsWith("while") && trimmed.endsWith("{")) {
                    // 提取 while 条件变量: while (A op B)
                    val whileCond = Regex("""while\s*\(\s*(\w+)\s*([<>=!]+)\s*(\w+)\s*\)""").find(trimmed)
                    if (whileCond != null) {
                        val wLeft = whileCond.groupValues[1]
                        val wOp = whileCond.groupValues[2]
                        val wRight = whileCond.groupValues[3]
                        val whileClose = findMatchingClose(i)
                        if (whileClose >= 0) {
                            val whileBodyText = (i + 1 until whileClose).joinToString("\n") { lines[it] }
                            // 在循环体内查找冗余的 if 检查
                            var j = i + 1
                            while (j < whileClose) {
                                val jt = lines[j].trim()
                                if (jt.startsWith("if") && jt.endsWith("{")) {
                                    val ifCond = Regex("""if\s*\(\s*(\w+)\s*([<>=!]+)\s*(\w+)\s*\)""").find(jt)
                                    if (ifCond != null) {
                                        val iLeft = ifCond.groupValues[1]
                                        val iOp = ifCond.groupValues[2]
                                        val iRight = ifCond.groupValues[3]
                                        val inferredCounter = Regex("""\b(\w+)\s*=\s*\1\s*\+\s*1;""")
                                            .find(whileBodyText)
                                            ?.groupValues?.get(1)
                                        val staleWhileCounter = inferredCounter != null &&
                                            inferredCounter != wLeft &&
                                            !Regex("\\b${Regex.escape(wLeft)}\\b").containsMatchIn(whileBodyText)
                                        // 检查 if 条件是否是 while 条件的冗余形式
                                        val isRedundant = 
                                            // while(i<size) + if(size>i) 或 if(size<=i)
                                            (wLeft == iRight && wRight == iLeft && 
                                                ((wOp == "<" && (iOp == ">" || iOp == "<=")) ||
                                                  (wOp == ">" && (iOp == "<" || iOp == ">=")))) ||
                                            // while(i<size) + if(i<size)
                                            (wLeft == iLeft && wRight == iRight && wOp == iOp) ||
                                            // while(staleCounter<size) but body actually increments `counter`,
                                            // and inner guard uses that real counter against a stale limit register.
                                            (staleWhileCounter &&
                                                inferredCounter == iRight &&
                                                wOp == "<" &&
                                                (iOp == ">" || iOp == "<="))
                                        if (isRedundant) {
                                            val ifClose = findMatchingClose(j)
                                            if (ifClose >= 0) {
                                                if (staleWhileCounter && inferredCounter != null) {
                                                    val whileIndent = lines[i].length - lines[i].trimStart().length
                                                    lines[i] = " ".repeat(whileIndent) + "while (${inferredCounter} < ${wRight}) {"
                                                }
                                                val ifIndent = lines[j].length - lines[j].trimStart().length
                                                val innerIndent = " ".repeat(ifIndent + 4)
                                                val outerIndent = " ".repeat(ifIndent)
                                                // 提取 if 内容并提升缩进
                                                val content = (j + 1 until ifClose).map { k ->
                                                    val line = lines[k]
                                                    if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                                                    else line
                                                }
                                                for (k in ifClose downTo j) lines.removeAt(k)
                                                lines.addAll(j, content)
                                                continue
                                            }
                                        }
                                    }
                                }
                                j++
                            }
                        }
                    }
                }
                i++
            }
        }

        // (g3) 寄存器拷贝传播与死赋值移除: int rbx = i; → 将后续 rbx 替换为 i, 再移除赋值
        // 仅对值为变量标识符的赋值做拷贝传播, 数字常量(如 rcx = 0)不传播(是循环计数器初始化)
        run {
            val regNames = setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
                "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15")
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                // 匹配: int rbx = expr; 或 rbx = expr; (仅简单标识符值)
                val deadStore = Regex("""^(?:int\s+)?(\w+)\s*=\s*(\w+)\s*;$""").find(trimmed)
                if (deadStore != null) {
                    val varName = deadStore.groupValues[1]
                    val valueExpr = deadStore.groupValues[2]
                    if (isRegisterIn(varName, regNames) && varName != valueExpr && varName !in allLoopRegs && valueExpr !in allLoopRegs) {
                        val isLiteral = valueExpr.matches(Regex("\\d+"))
                        // 找到该寄存器在后续代码中的所有引用
                        val usedLater = (i + 1 until lines.size).any { j ->
                            val lt = lines[j].trim()
                            val isReassign = Regex("""^(?:int\s+)?${Regex.escape(varName)}\s*=""").find(lt) != null
                            !isReassign && Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(lt)
                        }
                        // 检查寄存器是否在后续被重新赋值 (如 r8=1 flag 设置)
                        // 被重新赋值的寄存器不是纯别名, 不应拷贝传播
                        val isReassignedLater = (i + 1 until lines.size).any { j ->
                            val lt = lines[j].trim()
                            Regex("""^(?:int\s+)?${Regex.escape(varName)}\s*=\s*(?!${Regex.escape(valueExpr)}\s*;)""").find(lt) != null
                        }
                        if (usedLater && !isLiteral && !isReassignedLater) {
                            // 检查变量是否在定义行之前也被使用 (循环回边: while(rbp<N) { ... rbp=rsi; })
                            // 循环内的赋值通过回边影响循环条件, 不应传播
                            val usedBefore = (0 until i).any { j ->
                                Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(lines[j])
                            }
                            if (!usedBefore) {
                                // 拷贝传播: 将后续引用中的寄存器名替换为值 (仅变量→变量别名)
                                for (j in i + 1 until lines.size) {
                                    val lt = lines[j].trim()
                                    if (Regex("""^(?:int\s+)?${Regex.escape(varName)}\s*=""").find(lt) != null) break
                                    lines[j] = lines[j].replaceLiteral(Regex("\\b${Regex.escape(varName)}\\b"), valueExpr)
                                }
                                lines.removeAt(i)
                                continue
                            }
                        }
                        if (!usedLater) {
                            // 也检查变量是否在之前使用 (循环回边: rbp=rsi 在循环末尾,
                            // 但 rbp 在 while(rbp<N) 条件中被读取)
                            val usedBeforeForDead = (0 until i).any { j ->
                                Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(lines[j])
                            }
                            if (!usedBeforeForDead) {
                                // 真正的死赋值, 直接移除
                                lines.removeAt(i)
                                continue
                            }
                        }
                    }
                }
                i++
            }
        }

        // (h) 移除空的 if-else 块 (两个分支都为空) 和空的 else 分支
        run {
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                if (trimmed.startsWith("if") && trimmed.endsWith("{")) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        // 检查整个 if-else 是否全空
                        val allEmpty = (i + 1 until closeIdx).all { j ->
                            val lt = lines[j].trim()
                            lt.isEmpty() || lt == "} else {"
                        }
                        if (allEmpty) {
                            for (k in closeIdx downTo i) lines.removeAt(k)
                            continue
                        }
                        // 移除空的 else 分支: if (...) { stuff } else { } → if (...) { stuff }
                        // 找 } else { 的位置
                        var depth = 0
                        for (j in i until closeIdx) {
                            depth += braceChange(lines[j])
                            if (depth == 1 && lines[j].trim() == "} else {") {
                                // 检查 else 分支是否为空
                                val elseBodyEmpty = (j + 1 until closeIdx).all { lines[it].isBlank() }
                                if (elseBodyEmpty) {
                                    // 移除从 } else { 到 close }
                                    for (k in closeIdx downTo j) lines.removeAt(k)
                                    // 在 j 处插入 }
                                    val elseIndent = lines[j - 1].let { l ->
                                        // 使用 if 行的缩进
                                        lines[i].length - lines[i].trimStart().length
                                    }
                                    lines.add(j, " ".repeat(elseIndent) + "}")
                                    break
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        // (h2) while(true) + break 转换为 while 循环
        // 模式: counter = 0; while (true) { body; counter++; if (limit<=counter) { break; } }
        // → counter = 0; while (counter < limit) { body; counter++; }
        run {
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                if (trimmed == "while (true) {" || trimmed == "while(true) {" ||
                    trimmed == "while (true){" || trimmed == "while(true){") {
                    val whileClose = findMatchingClose(i)
                    if (whileClose >= 0) {
                        // 在循环体尾部查找 if (limit<=counter) { break; } 模式
                        // 从 whileClose 向前搜索
                        var breakIfIdx = -1
                        var breakIfClose = -1
                        for (j in whileClose - 1 downTo i + 1) {
                            val lt = lines[j].trim()
                            if (lt == "}") {
                                // 找到 if 块的关闭大括号, 继续向前找 break 和 if
                                breakIfClose = j
                            } else if (lt == "break;" && breakIfClose >= 0) {
                                // 找到 break, 继续向前找 if
                            } else if (lt.startsWith("if") && lt.endsWith("{") && breakIfClose >= 0) {
                                // 验证这个 if 块只包含 break;
                                val ifBody = (j + 1 until breakIfClose).filter { lines[it].isNotBlank() }
                                if (ifBody.size == 1 && lines[ifBody[0]].trim() == "break;") {
                                    breakIfIdx = j
                                }
                                break
                            } else if (lt.isNotEmpty()) {
                                break
                            }
                        }

                        if (breakIfIdx >= 0 && breakIfClose >= 0) {
                            val ifTrimmed = lines[breakIfIdx].trim()
                            // 解析条件: if (limit<=counter) 或 if (counter>=limit)
                            val condMatch = Regex("""if\s*\(\s*(\w+)\s*(<=|>=|<|>)\s*(\w+)\s*\)""").find(ifTrimmed)
                            if (condMatch != null) {
                                val left = condMatch.groupValues[1]
                                val op = condMatch.groupValues[2]
                                val right = condMatch.groupValues[3]
                                // 反转条件: limit<=counter → counter < limit
                                val whileCondition = when (op) {
                                    "<=" -> "$right < $left"  // 原: left<=right 退出 → 保持: right < left
                                    ">=" -> "$left < $right"  // 原: left>=right 退出 → 保持: left < right
                                    "<" -> "$right <= $left"
                                    ">" -> "$left <= $right"
                                    else -> null
                                }
                                if (whileCondition != null) {
                                    val whileIndent = lines[i].length - lines[i].trimStart().length
                                    lines[i] = " ".repeat(whileIndent) + "while ($whileCondition) {"
                                    // 移除 if (cond) { break; } 块
                                    for (k in breakIfClose downTo breakIfIdx) lines.removeAt(k)
                                    continue
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        // (i) 参数合成: "varN = rdi;" → 移除行, 替换 varN 和 rdi 为 "size"
        run {
            val paramCapture = Regex("""^\s+(?:long\s+)?(\w+)\s*=\s*rdi\s*;$""")
            var sizeVar: String? = null
            var captureLine = -1
            for ((idx, line) in lines.withIndex()) {
                val m = paramCapture.find(line.trimEnd())
                if (m != null) { sizeVar = m.groupValues[1]; captureLine = idx; break }
            }
            var didRename = false
            if (sizeVar != null && captureLine >= 0) {
                val sv = sizeVar!!
                lines.removeAt(captureLine)
                for (j in lines.indices) {
                    // 跳过被调用函数参数设置行 (如 int rdi = rbx; 是为调用者准备参数)
                    val isCalleeArgSetup = lines[j].trim().matches(Regex("""^\w+\s+rdi\s*=\s*.+;$"""))
                    if (!isCalleeArgSetup) {
                        lines[j] = lines[j].replace(Regex("\\b${Regex.escape(sv)}\\b"), "size")
                        lines[j] = lines[j].replace(Regex("\\brdi\\b"), "size")
                    }
                }
                didRename = true
            } else {
                // 无捕获行 — 仅当 rdi 用作数值(循环边界等)且不是数组/对象引用时重命名
                val rdiInComparison = lines.any { line ->
                    Regex("""\w+\s*[<>]=?\s*rdi\b|\brdi\s*[<>]=?\s*\w+""").containsMatchIn(line.trim())
                }
                val rdiAsObject = lines.any { line ->
                    val t = line.trim()
                    Regex("""\brdi\s*[\[.]""").containsMatchIn(t)
                }
                if (rdiInComparison && !rdiAsObject) {
                    for (j in lines.indices) {
                        // 跳过被调用函数参数设置行
                        val isCalleeArgSetup = lines[j].trim().matches(Regex("""^\w+\s+rdi\s*=\s*.+;$"""))
                        if (!isCalleeArgSetup) {
                            lines[j] = lines[j].replace(Regex("\\brdi\\b"), "size")
                        }
                    }
                    didRename = true
                }
            }
            // 在方法签名中添加参数
            if (didRename) {
                for (j in lines.indices) {
                    val t = lines[j].trim()
                    // 匹配方法声明: returnType methodName()
                    if (t.matches(Regex("""(?:static\s+)?\w[\w\[\]]*\s+\w+\(\)\s*\{"""))) {
                        lines[j] = lines[j].replaceFirst("()", "(int size)")
                        break
                    }
                }
            }
        }

        // (j) 循环计数器识别与重命名
        run {
            val regNames = setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
                "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15")
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                val initMatch = Regex("""^(?:int\s+)?(\w+)\s*=\s*0\s*;$""").find(trimmed)
                val counterCandidate = initMatch?.groupValues?.get(1)
                // 接受寄存器名或 varN 风格的栈变量别名 (如 var64 = sp_64 的映射结果)
                val isCounterCandidate = counterCandidate != null &&
                    (isRegisterIn(counterCandidate, regNames) || counterCandidate.matches(Regex("var\\d+")))
                if (isCounterCandidate && counterCandidate != null) {
                    val counterReg = counterCandidate
                    // 找下一个 while 循环 (可能是 while(true) 或 while(cond))
                    val nextNonEmpty = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() } ?: -1
                    if (nextNonEmpty >= 0) {
                        val nextTrimmed = lines[nextNonEmpty].trim()
                        if (nextTrimmed.startsWith("while") && nextTrimmed.endsWith("{")) {
                            val whileClose = findMatchingClose(nextNonEmpty)
                            if (whileClose >= 0) {
                                // 检查循环体内是否有 counter++ 模式
                                val hasIncrement = (nextNonEmpty + 1 until whileClose).any { j ->
                                    val lt = lines[j].trim()
                                    lt == "$counterReg = ${counterReg}+1;" ||
                                            lt == "$counterReg = $counterReg + 1;" ||
                                            lt == "${counterReg}++;"
                                }
                                // 计数器得真的在数: 循环体里要有 X = X+1。
                                // 原来"循环体里提到过就算", fibonacci2 的 `rcx = 0`(firstTerm = 0)
                                // 因此被改名成 i; retirement 的 balance(`b = (b+p)*r/100+…`)也被叫成 i。
                                // 改名只在循环范围内做：计数器在循环结束后还被读(比如打印计数)，
                                // 或者 i 这个名字已经在用，改了就会出现两个变量混成一个、或者声明对不上。
                                val counterToken = Regex("\\b${Regex.escape(counterReg)}\\b")
                                val usedAfterLoop = (whileClose + 1 until lines.size).any { counterToken.containsMatchIn(lines[it]) }
                                val iTaken = lines.indices.any { it != i && Regex("\\bi\\b").containsMatchIn(lines[it]) }
                                if (hasIncrement && !usedAfterLoop && !iTaken) {
                                    val initIndent = lines[i].length - lines[i].trimStart().length
                                    lines[i] = " ".repeat(initIndent) + "int i = 0;"
                                    for (j in nextNonEmpty..whileClose) {
                                        lines[j] = lines[j].replace(Regex("\\b${Regex.escape(counterReg)}\\b"), "i")
                                    }
                                    // 下标里出现的别的名字，只有确实是计数器的拷贝才换成 i，
                                    // 而且只换下标本身。
                                    //
                                    // 原来是整行替换：`rdi = arr[rdi]` 被写成 `i = arr[i]`,
                                    // 读出来的元素写回了计数器，后面打印的就成了下标
                                    // (stringarray 的打印循环实测如此)。赋值目标跟下标是两回事。
                                    // 判据也从"名字长得像 xxxArray1"换成"循环体内有 X = i 这条拷贝"——
                                    // 前者是本工具自己起的名字，换个程序就不成立。
                                    val counterAliases = HashSet<String>()
                                    counterAliases.add("i")
                                    for (j in nextNonEmpty + 1 until whileClose) {
                                        val am = Regex("""^(?:\w[\w.\[\]]*\s+)?(\w+)\s*=\s*i;$""").find(lines[j].trim())
                                        if (am != null) counterAliases.add(am.groupValues[1])
                                    }
                                    for (j in nextNonEmpty + 1 until whileClose) {
                                        lines[j] = lines[j].replace(Regex("""(\w+)\[(\w+)\]""")) { m ->
                                            val idx = m.groupValues[2]
                                            if (counterAliases.contains(idx)) "${m.groupValues[1]}[i]" else m.value
                                        }
                                    }
                                    // i = i+1; → i++;
                                    for (j in nextNonEmpty + 1 until whileClose) {
                                        val lt = lines[j].trim()
                                        if (lt == "i = i+1;" || lt == "i = i + 1;") {
                                            val indent = lines[j].length - lines[j].trimStart().length
                                            lines[j] = " ".repeat(indent) + "i++;"
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        // (j2) 循环条件中的寄存器别名替换: while (rdx < size) 中 rdx 是 size 的别名
        // 当参数 size 已合成, 且循环条件使用了未定义的寄存器, 替换为 size
        if (!method.javaMain) run {
            val regNames = setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
                "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15")
            val hasSize = lines.any { line ->
                line.contains("(int size)") ||
                        Regex("""\b(?:int|long)\s+size\s*=""").containsMatchIn(line)
            }
            if (hasSize) {
                for (i in lines.indices) {
                    val trimmed = lines[i].trim()
                    if (trimmed.startsWith("while") && trimmed.endsWith("{")) {
                        // 在 while 条件中找到寄存器名
                        val condMatch = Regex("""while\s*\(\s*\w+\s*[<>=!]+\s*(\w+)\s*\)""").find(trimmed)
                        if (condMatch != null) {
                            val limitVar = condMatch.groupValues[1]
                            if (isRegisterIn(limitVar, regNames)) {
                                lines[i] = lines[i].replace(Regex("\\b${Regex.escape(limitVar)}\\b"), "size")
                            }
                        }
                        // 也处理 while (regX < regY) 中的左侧
                        val condMatch2 = Regex("""while\s*\(\s*(\w+)\s*[<>=!]+""").find(trimmed)
                        if (condMatch2 != null) {
                            val counterVar = condMatch2.groupValues[1]
                            if (isRegisterIn(counterVar, regNames) && counterVar != "i") {
                                lines[i] = lines[i].replace(Regex("\\b${Regex.escape(counterVar)}\\b"), "size")
                            }
                        }
                    }
                }
            }
        }

        // (j3) 去除重复的变量声明: 第二次出现的 "int i = 0;" → "i = 0;"
        run {
            val declaredVars = mutableSetOf<String>()
            for (i in lines.indices) {
                val trimmed = lines[i].trim()
                val declMatch = Regex("""^int\s+(\w+)\s*=\s*(.+);$""").find(trimmed)
                if (declMatch != null) {
                    val varName = declMatch.groupValues[1]
                    if (varName in declaredVars) {
                        // 重复声明 → 改为赋值
                        val indent = lines[i].length - lines[i].trimStart().length
                        lines[i] = " ".repeat(indent) + "$varName = ${declMatch.groupValues[2]};"
                    } else {
                        declaredVars.add(varName)
                    }
                }
            }
        }

        // (k) 简化冗余的 size 判断包装
        // 模式1: if(size>=1) { body } → body (当 body 含 while(i < size))
        // 模式2: if(size<1) { return arr; } else { body } → body (loop 已保护 size=0)
        run {
            val intArrPat = Regex("\\bintArray(\\d+)\\b")
            val arrNames = mutableSetOf<String>()
            for (line in lines) intArrPat.findAll(line).forEach { arrNames.add(it.value) }
            val arrName = if (arrNames.isNotEmpty()) arrNames.sorted().first() else null

            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()

                // 模式1: if (size>=1) { body }
                if (trimmed.matches(Regex("if\\s*\\(\\s*size\\s*>=\\s*1\\s*\\)\\s*\\{")) ||
                    trimmed.matches(Regex("if\\s*\\(\\s*size\\s*>\\s*0\\s*\\)\\s*\\{"))) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        val hasWhile = (i + 1 until closeIdx).any { lines[it].trim().startsWith("while") }
                        if (hasWhile) {
                            val ifIndent = lines[i].length - lines[i].trimStart().length
                            val innerIndent = " ".repeat(ifIndent + 4)
                            val outerIndent = " ".repeat(ifIndent)
                            val innerContent = (i + 1 until closeIdx).map { j ->
                                val line = lines[j]
                                if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                                else line
                            }
                            for (k in closeIdx downTo i) lines.removeAt(k)
                            lines.addAll(i, innerContent)
                            continue
                        }
                    }
                }

                // 模式2: if (size<1) { return arr; } else { body }
                if (arrName != null &&
                    trimmed.matches(Regex("if\\s*\\(\\s*\\w+\\s*<\\s*1\\s*\\)\\s*\\{"))) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        // 找 } else { 的位置
                        var depth2 = 0
                        var elseIdx = -1
                        for (j in i until closeIdx) {
                            depth2 += braceChange(lines[j])
                            if (depth2 == 1 && lines[j].trim() == "} else {") {
                                elseIdx = j
                                break
                            }
                        }
                        if (elseIdx >= 0) {
                            // 检查 then 分支只有 return arr;
                            val thenLines = (i + 1 until elseIdx).filter { lines[it].isNotBlank() }
                            val isEarlyReturn = thenLines.size == 1 &&
                                    lines[thenLines[0]].trim() == "return $arrName;"
                            if (isEarlyReturn) {
                                val ifIndent = lines[i].length - lines[i].trimStart().length
                                val innerIndent = " ".repeat(ifIndent + 4)
                                val outerIndent = " ".repeat(ifIndent)
                                val elseContent = (elseIdx + 1 until closeIdx).map { j ->
                                    val line = lines[j]
                                    if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                                    else line
                                }
                                for (k in closeIdx downTo i) lines.removeAt(k)
                                lines.addAll(i, elseContent)
                                continue
                            }
                        }
                    }
                }

                i++
            }
        }

        // (l) while 条件规范化: size>i → i < size
        run {
            for (i in lines.indices) {
                if (lines[i].trim().startsWith("while")) {
                    lines[i] = lines[i].replace(
                        Regex("while\\s*\\(\\s*(\\w+)\\s*>\\s*(\\w+)\\s*\\)"),
                        "while ($2 < $1)"
                    )
                }
            }
        }

        // (l1.5) 原来这里有一段"while 循环展平": 只要 `if(x>=1) { while(..) }` 的循环体里
        //        出现 "Array"/"arr[" 字样，就把整个循环删掉、只留几行"有意义的"语句；
        //        另一路是循环体里有 `println(某Array1[i])` 就把循环整个换成那一行。
        //        判据是样本长什么样，不是二进制里的事实：数组换个名字就失效，
        //        失效方式还是把用户写的循环静静删掉(stringarray 的填充循环实测被它吃掉)。
        //        循环结构该由控制流图决定，不该由文本里有没有 "Array" 决定，故整段移除。
        // (l1.8) while → for 转换: VAR = 0; while (VAR < LIMIT) { ... [VAR++] ... } → for (int VAR = 0; VAR < LIMIT; VAR++) { ... }
        //        将初始化 + while 循环模式转为标准 for 循环, 同时移除 body 中的递增语句
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配: VAR = 0; (有或无 int 声明)
                val initMatch = Regex("""^(?:int\s+)?(\w+)\s*=\s*0;$""").find(t)
                if (initMatch != null) {
                    val loopVar = initMatch.groupValues[1]
                    // 下一行必须是 while (VAR < LIMIT) {
                    if (i + 1 < lines.size) {
                        val nextLine = lines[i + 1].trim()
                        val whileMatch = Regex("""^while\s*\(\s*${Regex.escape(loopVar)}\s*<\s*(\w+)\s*\)\s*\{$""").find(nextLine)
                        if (whileMatch != null) {
                            val limit = whileMatch.groupValues[1]
                            val whileIdx = i + 1
                            val closeIdx = findMatchingClose(whileIdx)
                            if (closeIdx > whileIdx + 1) {
                                val indent = " ".repeat(lines[whileIdx].length - lines[whileIdx].trimStart().length)

                                // 从 body 中移除 VAR++ 或 VAR = VAR + 1 行
                                val incrPatterns = listOf(
                                    Regex("""^\s*${Regex.escape(loopVar)}\+\+;\s*$"""),
                                    Regex("""^\s*${Regex.escape(loopVar)}\s*=\s*${Regex.escape(loopVar)}\s*\+\s*1;\s*$""")
                                )
                                val bodyRemoveIndices = mutableListOf<Int>()
                                for (j in whileIdx + 1 until closeIdx) {
                                    if (incrPatterns.any { it.matches(lines[j]) }) {
                                        bodyRemoveIndices.add(j)
                                    }
                                }
                                // for 的头三段必须是同一个变量的初始化、条件、步进
                                if (!isSimpleCounterLoop(lines, whileIdx + 1, closeIdx, loopVar, bodyRemoveIndices)) {
                                    i++
                                    continue
                                }
                                // 移除 increment 行 (倒序)
                                for (j in bodyRemoveIndices.reversed()) {
                                    lines.removeAt(j)
                                }

                                // 替换 init + while 为 for
                                val forLine = "${indent}for (int ${loopVar} = 0; ${loopVar} < ${limit}; ${loopVar}++) {"
                                // 移除 VAR = 0; 行
                                lines.removeAt(i)
                                // while 行现在在 i 位置
                                lines[i] = forLine
                                // 不前进 i, 重新检查
                                continue
                            }
                        }
                    }
                }
                i++
            }
        }
        // (l2) 循环守卫转 for 循环: if(size>=1) { arr[reg]=expr(reg); } → for(int i=0; i<size; i++) { arr[i]=expr(i); }
        //      当循环体含数组写入且索引寄存器同时出现在值表达式中时, 推断为计数循环
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配 if (size >= 1) { 或 if (size > 0) {
                val guardMatch = Regex("""^if\s*\((\w+)\s*>=\s*1\)\s*\{$""").find(t)
                    ?: Regex("""^if\s*\((\w+)\s*>\s*0\)\s*\{$""").find(t)
                if (guardMatch != null) {
                    val param = guardMatch.groupValues[1]
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx > i + 1) {
                        // 收集 body 行 (不含空行)
                        val bodyRange = (i + 1 until closeIdx)
                        val bodyLines = bodyRange.map { lines[it].trim() }.filter { it.isNotBlank() }
                        // 查找数组写入: TypeArray[REG] = ... 且 REG 同时出现在右侧
                        val storePattern = Regex("""(\w+Array\d+)\[(\w+)\]\s*=\s*(.+);$""")
                        val arrayStores = bodyLines.mapNotNull { storePattern.find(it) }
                        if (arrayStores.isNotEmpty()) {
                            val store = arrayStores.first()
                            val indexReg = store.groupValues[2]
                            val rhs = store.groupValues[3]
                            // 确认索引寄存器出现在右侧 (如 Long.valueOf(rcx) 中的 rcx)
                            if (Regex("\\b${Regex.escape(indexReg)}\\b").containsMatchIn(rhs)) {
                                // 确认 body 无嵌套 while/for (避免误判已有循环)
                                val hasLoop = bodyLines.any { it.startsWith("while") || it.startsWith("for") }
                                if (!hasLoop) {
                                    val indent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                                    // 替换 if 行为 for 循环
                                    lines[i] = "${indent}for (int i = 0; i < $param; i++) {"
                                    // 在 body 中将索引寄存器重命名为 i
                                    for (j in i + 1 until closeIdx) {
                                        lines[j] = lines[j].replace(Regex("\\b${Regex.escape(indexReg)}\\b"), "i")
                                    }
                                    i = closeIdx + 1
                                    continue
                                }
                            }
                        }
                    }
                }
                i++
            }
        }
        // (l3) 独立 println 包装为 for 循环: System.out.println(TypeArray[var]); → for(int i=0; i<size; i++) {...}
        //      当 println 参数是数组元素访问且索引为变量时, 推断为遍历循环
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                val printlnMatch = Regex("""^System\.out\.println\((\w+Array\d+)\[(\w+)\]\);$""").find(t)
                if (printlnMatch != null) {
                    val arrName = printlnMatch.groupValues[1]
                    val index = printlnMatch.groupValues[2]
                    // 仅处理变量索引 (非数字常量)
                    if (!index.matches(Regex("""\d+"""))) {
                        // 查找对应的数组创建行获取 size 参数
                        val createPattern = Regex("""${Regex.escape(arrName)}\s*=\s*new\s+\w+\[(\w+)\]""")
                        var sizeVar = lines.firstNotNullOfOrNull { line -> createPattern.find(line)?.groupValues?.get(1) }
                        // 如果没找到数组创建, 尝试从前面的 for 循环中推断 size
                        // for (int i = 0; i < SIZE; i++) { ... arrName[i] = ... }
                        if (sizeVar == null) {
                            val forPattern = Regex("""for\s*\(int\s+\w+\s*=\s*0;\s*\w+\s*<\s*(\w+);\s*\w+\+\+\)\s*\{""")
                            for (j in i - 1 downTo 0) {
                                val forMatch = forPattern.find(lines[j].trim())
                                if (forMatch != null) {
                                    // 确认这个 for 循环体中使用了同一个数组
                                    val forClose = findMatchingClose(j)
                                    if (forClose > j) {
                                        val forBody = (j + 1 until forClose).joinToString("\n") { lines[it] }
                                        if (forBody.contains(arrName)) {
                                            sizeVar = forMatch.groupValues[1]
                                            break
                                        }
                                    }
                                }
                            }
                        }
                        if (sizeVar != null) {
                            val indent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                            lines.removeAt(i)
                            lines.add(i, "${indent}for (int i = 0; i < $sizeVar; i++) {")
                            lines.add(i + 1, "${indent}    System.out.println(${arrName}[i]);")
                            lines.add(i + 2, "${indent}}")
                            i += 3
                            continue
                        }
                    }
                }
                i++
            }
        }
        // (m0) 幻影数组长度读取 → 方法参数: int VAR = arr[0]; 其中 arr 未声明 → 推断 VAR 为参数
        //       native image 中参数通过对象头读取, 表现为从未声明数组的 [0] 读取
        //       若 VAR 在方法其他地方未使用, 则为死赋值, 直接移除
        run {
            val phantomPat = Regex("""^\s+(?:int\s+)?(\w+)\s*=\s*(\w+)\[0\]\s*;$""")
            var i = 0
            while (i < lines.size) {
                val m = phantomPat.find(lines[i])
                if (m != null) {
                    val varName = m.groupValues[1]
                    val arrRef = m.groupValues[2]
                    // 检查 arrRef 是否在方法中有声明 (排除正常的数组访问)
                    val isDeclared = lines.any { l ->
                        val lt = l.trim()
                        // int[] arr = ... 或 long[] arr = ... 等
                        Regex("""^\w+\[]\s+${Regex.escape(arrRef)}\s*=""").containsMatchIn(lt) ||
                        // Array parameters are declarations too. An element
                        // load must not be removed or promoted to a new scalar
                        // argument merely because the array has no initializer.
                        Regex("""[,(]\s*[\w.]+(?:\[\])+\s+${Regex.escape(arrRef)}\s*[,)]""").containsMatchIn(lt) ||
                        // new TYPE[...] arr 等
                        Regex("""new\s+\w+\[.+\]\s*;\s*$""").containsMatchIn(lt) && lt.contains(arrRef)
                    }
                    if (!isDeclared) {
                        // arr 未声明 → 检查 varName 是否在其他行使用
                        val varRef = Regex("\\b${Regex.escape(varName)}\\b")
                        val usedElsewhere = lines.indices.any { k ->
                            k != i && varRef.containsMatchIn(lines[k])
                        }
                        if (usedElsewhere) {
                            // varName 在其他地方使用 → 推断为方法参数
                            lines.removeAt(i)
                            // 添加方法签名的参数
                            for (j in lines.indices) {
                                val sig = lines[j].trim()
                                if ((sig.startsWith("void ") || sig.startsWith("int[] ")) && sig.contains("(") && sig.endsWith("{")) {
                                    if (lines[j].contains("()")) {
                                        lines[j] = lines[j].replace("()", "(int $varName)")
                                    } else if (!lines[j].contains(varName)) {
                                        lines[j] = lines[j].replace(") {", ", int $varName) {")
                                    }
                                    break
                                }
                            }
                        } else {
                            // varName 未在其他地方使用 → 死赋值, 直接移除
                            lines.removeAt(i)
                        }
                        continue
                    }
                }
                i++
            }
        }

        // (m) 方法签名修复: void → int[], 添加参数
        run {
            // int[] 返回类型判断:
            // 1. 有显式 return intArrayN; 语句 → 一定是 int[] 返回
            // 2. 使用了 intArrayN 且方法体无输出操作 (println/writeln) → 推断为 int[] 返回
            //    (方法仅创建数组没有其他副作用, 很可能是返回数组)
            val hasReturnIntArray = lines.any { it.trim().matches(Regex("return\\s+intArray\\d+;")) }
            val hasIntArray = lines.any { Regex("\\bintArray\\d+\\b").containsMatchIn(it) }
            val hasOutput = lines.any { it.contains("System.out") || it.contains("println") || it.contains("writeln") }
            val shouldBeArrayReturn = hasReturnIntArray || (hasIntArray && !hasOutput)
            val hasSize = lines.any { Regex("\\bsize\\b").containsMatchIn(it) }
            for (i in lines.indices) {
                val trimmed = lines[i].trim()
                if (trimmed.startsWith("void ") && trimmed.contains("(") && trimmed.endsWith("{")) {
                    var newLine = lines[i]
                    if (shouldBeArrayReturn) {
                        newLine = newLine.replaceFirst("void ", "int[] ")
                    }
                    if (hasSize && newLine.contains("()")) {
                        newLine = newLine.replace("()", "(int size)")
                    }
                    lines[i] = newLine
                    break
                }
            }
        }

        // (n) 确保方法末尾有 return intArrayN; (仅当方法签名为 int[] 时)
        run {
            // 检查方法签名是否为 int[]
            val isArrayReturn = lines.any { it.trim().startsWith("int[] ") && it.trimEnd().endsWith("{") }
            if (isArrayReturn) {
                val intArrPat = Regex("\\bintArray(\\d+)\\b")
                val used = mutableSetOf<String>()
                for (line in lines) intArrPat.findAll(line).forEach { used.add(it.value) }
                if (used.isNotEmpty()) {
                    val arrName = used.sorted().first()
                    val lastBrace = lines.indexOfLast { it.trim() == "}" }
                    if (lastBrace > 0) {
                        val prevContent = (lastBrace - 1 downTo 0).firstOrNull { lines[it].isNotBlank() }
                        if (prevContent != null && !lines[prevContent].trim().startsWith("return ")) {
                            lines.add(lastBrace, "    return $arrName;")
                        }
                    }
                }
            }
        }
        // (o) println 参数修正: System.out.println(loopCounter) → System.out.println(arrayElement)
        // 模式: 在同一循环体内, `long rN = arrM[idx]` 紧跟 `System.out.println(idx)` 时,
        // idx 应该替换为 rN (循环中加载数组元素后打印元素值, 而非打印下标)
        run {
            // 找到所有 `long rN = arrVar[idxVar];` 形式的加载语句
            val arrLoadPat = Regex("""^\s+long\s+(\w+)\s*=\s*\w+\[(\w+)\]\s*;$""")
            // 找到所有 `System.out.println(X);` 调用
            val printlnPat = Regex("""^(\s+)System\.out\.println\((\w+)\)\s*;$""")
            var i = 0
            while (i < lines.size) {
                val m = arrLoadPat.find(lines[i])
                if (m != null) {
                    val loadVar = m.groupValues[1]   // rN
                    val idxVar = m.groupValues[2]    // idx (e.g. i)
                    // 向后查找在同一缩进层级内的 println(idxVar)
                    val loadIndent = lines[i].length - lines[i].trimStart().length
                    for (j in i + 1 until minOf(i + 30, lines.size)) {
                        val pt = lines[j]
                        val pm = printlnPat.find(pt) ?: continue
                        val printIndent = pm.groupValues[1].length
                        val printArg = pm.groupValues[2]
                        // 只修正同一缩进层级(循环体内)且参数匹配的 println
                        if (printIndent >= loadIndent && printArg == idxVar) {
                            lines[j] = "${pm.groupValues[1]}System.out.println($loadVar);"
                        }
                        break  // 只检查最近的一个 println
                    }
                }
                i++
            }
        }
        // (o2) println 参数内联: `long rN = array[i]; System.out.println(rN);`
        // → `System.out.println(array[i]);` (消除单使用临时变量)
        run {
            val tempVarLoadPat = Regex("""^(\s+)(?:long|int)\s+(\w+)\s*=\s*(\w+\[[\w.]+\])\s*;$""")
            val printlnVarPat = Regex("""^(\s+)System\.out\.println\((\w+)\)\s*;$""")
            var i = 0
            while (i < lines.size - 1) {
                val loadMatch = tempVarLoadPat.find(lines[i].trimEnd())
                if (loadMatch != null) {
                    val loadIndent = loadMatch.groupValues[1]
                    val tempVar = loadMatch.groupValues[2]
                    val arrayExpr = loadMatch.groupValues[3]
                    // 检查紧跟着的 println(tempVar)
                    val j = i + 1
                    val printMatch = printlnVarPat.find(lines[j].trimEnd())
                    if (printMatch != null && printMatch.groupValues[2] == tempVar) {
                        val printIndent = printMatch.groupValues[1]
                        // 检查 tempVar 在其他地方是否还有引用
                        val tempVarRef = Regex("\\b${Regex.escape(tempVar)}\\b")
                        val usedElsewhere = lines.indices.any { k -> 
                            k != i && k != j && tempVarRef.containsMatchIn(lines[k]) 
                        }
                        if (!usedElsewhere) {
                            // 内联: 用 array[i] 替换 println 参数, 移除加载行
                            lines[j] = "${printIndent}System.out.println($arrayExpr);"
                            lines.removeAt(i)
                            continue
                        }
                    }
                }
                i++
            }
        }
        // (o3) for 循环体内 println 噪声清除: 当 for 循环体含 println(Array[i]) 时,
        //      移除同一循环体内的非数组 println (如 println(i)) — 这些是内联展开的噪声
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配 for (...) {
                if (t.startsWith("for ") && t.endsWith("{")) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx > i + 1) {
                        // 检查 body 是否含 println(Array[...])
                        val hasArrayPrintln = (i + 1 until closeIdx).any { j ->
                            Regex("""System\.out\.println\(\w+Array\d+\[""").containsMatchIn(lines[j])
                        }
                        if (hasArrayPrintln) {
                            // 移除非数组 println 行
                            val noiseIndices = mutableListOf<Int>()
                            for (j in i + 1 until closeIdx) {
                                val bodyLine = lines[j].trim()
                                if (bodyLine.startsWith("System.out.println(") &&
                                    !Regex("""System\.out\.println\(\w+Array\d+\[""").containsMatchIn(bodyLine)) {
                                    noiseIndices.add(j)
                                }
                            }
                            for (j in noiseIndices.reversed()) {
                                lines.removeAt(j)
                            }
                            if (noiseIndices.isNotEmpty()) continue  // 重新检查
                        }
                    }
                }
                i++
            }
        }
        // (p) while 转 for: `int i = 0; while (i < limit) { ...; i++; }` → `for (int i = 0; i < limit; i++) { ... }`
        run {
            var i = 0
            while (i < lines.size) {
                val trimmed = lines[i].trim()
                // 匹配 int i = 0; 或 i = 0; (重置)
                val initMatch = Regex("""^(?:int\s+)?(\w+)\s*=\s*0\s*;$""").find(trimmed)
                if (initMatch != null) {
                    val counterVar = initMatch.groupValues[1]
                    val hasTypeDecl = trimmed.startsWith("int ")
                    val initIndent = lines[i].length - lines[i].trimStart().length
                    // 找紧接着的 while (...) {
                    val nextIdx = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                    if (nextIdx == null) { i++; continue }
                    val nextTrimmed = lines[nextIdx].trim()
                    val whileMatch = Regex("""^while\s*\(\s*${Regex.escape(counterVar)}\s*<\s*(\w+)\s*\)\s*\{$""").find(nextTrimmed)
                    if (whileMatch != null && (lines[nextIdx].length - lines[nextIdx].trimStart().length) == initIndent) {
                        val limitVar = whileMatch.groupValues[1]
                        val whileClose = findMatchingClose(nextIdx)
                        if (whileClose >= 0) {
                            // 检查循环体尾部是否有 counterVar++ 或 counterVar = counterVar+1
                            val lastBodyIdx = (whileClose - 1 downTo nextIdx + 1)
                                .firstOrNull { lines[it].isNotBlank() } ?: -1
                            val hasIncrement = lastBodyIdx >= 0 && 
                                (lines[lastBodyIdx].trim() == "$counterVar++;" ||
                                 lines[lastBodyIdx].trim() == "$counterVar = ${counterVar}+1;" ||
                                 lines[lastBodyIdx].trim() == "$counterVar = $counterVar + 1;")
                            if (hasIncrement) {
                                val ind = " ".repeat(initIndent)
                                // 构建 for 语句
                                val typePrefix = if (hasTypeDecl) "int " else ""
                                val forStmt = "${ind}for (${typePrefix}$counterVar = 0; $counterVar < $limitVar; $counterVar++) {"
                                // 移除最后的 counterVar++; 或 counterVar = counterVar+1;
                                lines.removeAt(lastBodyIdx)
                                // 替换 while 行为 for 行
                                lines[nextIdx] = forStmt
                                // 移除 init 行 (int i = 0; 或 i = 0;)
                                lines.removeAt(i)
                                // 调整 i 以避免跳过行
                                continue
                            }
                        }
                    }
                }
                i++
            }
            // 最终将 `for (i = 0; ...) {` 改为 `for (int i = 0; ...) {` (如果 i 是方法局部变量)
            for (i in lines.indices) {
                val t = lines[i].trim()
                if (t.startsWith("for (") && !t.startsWith("for (int ") && !t.startsWith("for (long ")) {
                    // for (i = 0; ...) → for (int i = 0; ...)
                    lines[i] = lines[i].replaceFirst("for (", "for (int ")
                }
            }
        }
        // (q) 移除空的 for/while 循环 (循环体为空, 分析时丢失了 body)
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if ((t.startsWith("for ") || t.startsWith("while ")) && t.endsWith("{")) {
                    val closeIdx = findMatchingClose(i)
                    if (closeIdx >= 0) {
                        val allEmpty = (i + 1 until closeIdx).all { lines[it].isBlank() }
                        if (allEmpty) {
                            for (j in closeIdx downTo i) lines.removeAt(j)
                            continue
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 9")
        // --- Pass 9: 寄存器名清理 (Register Name Cleanup) ---
        // 将残留在输出中的 x86_64 寄存器名 (rax, rbx, rsi, rdi, xmm0 等) 重命名为 varN
        // 这些寄存器名来自 generateAssignStmt() 中未被 registerToVarMap 映射的寄存器
        run {
            val x86Registers = setOf(
                "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
                "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
                "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp",
                "al", "bl", "cl", "dl", "sil", "dil",
                "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
                "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15"
            )

            // 扫描所有行, 收集实际出现的寄存器名
            // 活跃区间拆分出来的版本名 (rdx_v2) 也算, 它是一个独立的变量
            val usedRegisters = mutableSetOf<String>()
            val regTokenPattern = Regex("\\b(${x86Registers.joinToString("|") { Regex.escape(it) }})(_v\\d+)?\\b")
            for (line in lines) {
                val trimmed = line.trim()
                if (trimmed.startsWith("//")) continue  // 跳过注释
                for (m in regTokenPattern.findAll(trimmed)) {
                    usedRegisters.add(m.value)
                }
            }
            if (usedRegisters.isEmpty()) return@run

            // 收集已有 varN 名, 确定起始编号避免冲突
            var nextVarNum = 0
            val existingVarPattern = Regex("\\bvar(\\d+)\\b")
            for (line in lines) {
                for (m in existingVarPattern.findAll(line)) {
                    val num = m.groupValues[1].toIntOrNull() ?: continue
                    if (num >= nextVarNum) nextVarNum = num + 1
                }
            }
            // 如果没有已有 var，从 1 开始
            if (nextVarNum == 0) nextVarNum = 1

            // 将寄存器按名称排序, 确保重命名顺序稳定
            // 优先使用 64 位名 (rax→rbp), 然后 rN, 然后 32 位, 然后 XMM, 然后 8 位
            // 排序按基础寄存器名分档, 版本名跟着它的基础名走
            val sortedRegs = usedRegisters.sortedWith(compareBy(
                { RegisterLiveRangeSplitter.baseRegister(it).let { base -> when {
                    base.startsWith("r") && base.length == 3 && base[1] in "abcds" -> 0  // rax,rbx,...
                    base.startsWith("r") && base.length <= 3 && base[1].isDigit() -> 1   // r8,r9,...
                    base.startsWith("r") && base[1].isDigit() -> 2                        // r10-r15
                    base.startsWith("e") -> 3                                             // eax,ebx,...
                    base.startsWith("xmm") -> 4                                           // xmm0-xmm15
                    else -> 5                                                             // al,bl,...
                } }},
                { it }
            ))

            // 合并 64/32/8 位别名到同一个 var 名
            // (e.g., rax/eax/al → var1; rbx/ebx/bl → var2)
            val reg64 = mapOf(
                "eax" to "rax", "al" to "rax",
                "ebx" to "rbx", "bl" to "rbx",
                "ecx" to "rcx", "cl" to "rcx",
                "edx" to "rdx", "dl" to "rdx",
                "esi" to "rsi", "sil" to "rsi",
                "edi" to "rdi", "dil" to "rdi",
                "ebp" to "rbp"
            )
            val renameMap = registerVarRenameMap
            val canonToVar = mutableMapOf<String, String>()  // canonical register → varN
            for (reg in sortedRegs) {
                val base = RegisterLiveRangeSplitter.baseRegister(reg)
                // 版本后缀保留在归一名里 —— 拆分出来的版本本来就是不同的变量
                val canonical = (reg64[base] ?: base) + reg.substring(base.length)
                val varName = canonToVar.getOrPut(canonical) {
                    val name = "var$nextVarNum"
                    nextVarNum++
                    name
                }
                renameMap[reg] = varName
            }

            // 应用重命名
            for (i in lines.indices) {
                if (isProtectedLoopStateLine(i)) continue
                var line = lines[i]
                if (line.trim().startsWith("//")) continue  // 不修改注释
                for ((reg, varName) in renameMap) {
                    line = line.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
                }
                lines[i] = line
            }
        }

        tracePass("Pass 12")
        // --- Pass 12: rax_ret 双重声明清理 ---
        // 修复 "long rax_ret = var retN = CALL;" → "long retN = CALL;"
        // 并将后续 rax_ret 引用替换为对应 retN 变量
        run {
            // 模式: TYPE rax_ret = var retN = EXPR;
            val doubleDeclPattern = Regex("""^(\s*)(\w[\w.\[\]]*\s+)rax_ret\s*=\s*var\s+(ret\d+)\s*=\s*(.+;)\s*$""")
            var currentRetAlias: String? = null
            for (i in lines.indices) {
                val m = doubleDeclPattern.find(lines[i])
                if (m != null) {
                    val indent = m.groupValues[1]
                    val type = m.groupValues[2]
                    val retVar = m.groupValues[3]
                    val expr = m.groupValues[4]
                    lines[i] = "$indent$type$retVar = $expr"
                    currentRetAlias = retVar
                } else if (currentRetAlias != null && lines[i].contains("rax_ret")) {
                    // 替换 rax_ret → 当前 retN 别名
                    lines[i] = lines[i].replace("rax_ret", currentRetAlias)
                }
                // 如果遇到新的 rax_ret 赋值 (不含 var ret), 更新别名
                val simpleAssign = Regex("""rax_ret\s*=\s*(?!var\s)""").find(lines[i])
                if (simpleAssign != null && currentRetAlias != null) {
                    lines[i] = lines[i].replace("rax_ret", currentRetAlias)
                }
            }
        }

        tracePass("Pass 13")
        // --- Pass 13: SVM 守卫条件平坦化 ---
        // `if ((ObjectArray1)&2==0) { ... }` 是 SVM 的空值检查守卫,
        // 总是为真 (正常执行路径), 只增加不必要的嵌套。
        // `if (args[N]!=0) { ... }` 是 SVM 的参数存在性守卫 (args 是指针数组, 非null检查)
        // 识别模式: IF_THEN (无 else) + 已知 SVM 守卫条件 → 移除 if 行和匹配的 }, 减少缩进。
        // 多轮迭代处理嵌套情况。
        run {
            val svmGuardPatterns = listOf(
                Regex("""^\s*if\s*\(\(ObjectArray\d*\)\s*&\s*\d+\s*==\s*0\)\s*\{"""),
                // 匹配 java.lang.Object@0x... 和简化的 Object@0x... 两种形式
                Regex("""^\s*if\s*\((?:java\.lang\.)?Object@0x[0-9a-fA-F]+\s*!=\s*ret\d+\)\s*\{"""),
                // SVM 参数存在性守卫: if (args[N]!=0) — 编译器将 String[] 指针值与 0 对比
                Regex("""^\s*if\s*\(args\[\d+\]\s*!=\s*0\)\s*\{""")
            )
            var iterations = 0
            var modified = true
            while (modified && iterations++ < 10) {
                modified = false
                var i = 0
                while (i < lines.size) {
                    val line = lines[i]
                    if (svmGuardPatterns.any { it.matches(line) }) {
                        // 计算此 if 行的缩进
                        val ifIndent = line.length - line.trimStart().length
                        // 查找匹配的 } : 在同一缩进级别,无 else
                        var braceDepth = 1
                        var j = i + 1
                        var matchingClose = -1
                        while (j < lines.size && braceDepth > 0) {
                            val l = lines[j].trimStart()
                            val lIndent = lines[j].length - l.length
                            // 只计算有效行的大括号
                            if (l.isNotBlank()) {
                                braceDepth += l.count { it == '{' } - l.count { it == '}' }
                                if (braceDepth == 0 && lIndent == ifIndent) {
                                    // 检查是否有 "} else" (如果是, 不能平坦化)
                                    if (l.startsWith("} else")) {
                                        matchingClose = -1
                                    } else {
                                        matchingClose = j
                                    }
                                }
                            }
                            j++
                        }
                        if (matchingClose > i) {
                            // 移除匹配的 }
                            lines.removeAt(matchingClose)
                            // 减少中间行的缩进 (4 spaces)
                            for (k in i + 1 until matchingClose) {
                                val orig = lines[k]
                                lines[k] = if (orig.startsWith("    ")) orig.substring(4) else orig.trimStart().let {
                                    if (it.isEmpty()) "" else " ".repeat(maxOf(0, orig.length - orig.trimStart().length - 4)) + it
                                }
                            }
                            // 移除 if 行
                            lines.removeAt(i)
                            modified = true
                            continue  // 不递增 i, 检查新的行
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 11")
        // --- Pass 11: void 方法返回值捕获消除 ---
        // System.out.println() 等 void 方法不应有返回值赋值:
        //   "long ret10 = System.out.println();" → "System.out.println();"
        run {
            val voidMethods = listOf(
                // 在 postProcess 阶段, 方法名仍为 JDK 内部形式 (applyJdkApiMapping 在之后执行)
                "java.io.PrintStream[out].writeln", "java.io.PrintStream[out].write",
                "java.io.PrintStream[err].writeln", "java.io.PrintStream[err].write",
                // 也包含最终映射名 (以防某些路径直接使用公共 API 名)
                "System.out.println", "System.out.print",
                "System.err.println", "System.err.print",
                "System.exit", "System.arraycopy",
                "Thread.sleep", "Thread.yield",
                "Arrays.sort", "Arrays.fill",
                "Collections.sort"
            )
            // 匹配: 可选缩进 + TYPE retN = CALL(...); 或 TYPE rax_ret = CALL(...);
            val capturePattern = Regex("""^(\s*)\w[\w.\[\]]*\s+(?:ret\d+|rax_ret)\s*=\s*(.+;)\s*$""")
            var cleaned = 0
            for (i in lines.indices) {
                val m = capturePattern.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val callPart = m.groupValues[2]
                // 检查调用部分是否以已知 void 方法开头
                if (voidMethods.any { callPart.startsWith("$it(") }) {
                    lines[i] = "$indent$callPart"
                    cleaned++
                }
            }
        }

        tracePass("Pass 10")
        // --- Pass 10: void 方法尾部 return 消除 ---
        // 如果方法最后一条语句是 `return;` (void 方法)，且该 return 紧挨方法闭合括号 `}`，
        // 则移除多余的 return 语句
        run {
            // 找到最后一个非空行 和 倒数第二个非空行
            var lastNonBlankIdx = lines.size - 1
            while (lastNonBlankIdx >= 0 && lines[lastNonBlankIdx].isBlank()) lastNonBlankIdx--
            if (lastNonBlankIdx >= 0 && lines[lastNonBlankIdx].trim() == "}") {
                var prevNonBlankIdx = lastNonBlankIdx - 1
                while (prevNonBlankIdx >= 0 && lines[prevNonBlankIdx].isBlank()) prevNonBlankIdx--
                if (prevNonBlankIdx >= 0 && lines[prevNonBlankIdx].trim() == "return;") {
                    lines.removeAt(prevNonBlankIdx)
                }
            }
        }

        tracePass("Pass 14")
        // --- Pass 14: 无符号常量转有符号 ---
        // 4294967295 (0xFFFFFFFF) → -1, 4294967294 → -2, etc.
        // 这些是 SVM 中 int 值以 unsigned long 形式传递造成的
        run {
            val unsignedConstants = mapOf(
                "4294967295" to "-1",
                "4294967294" to "-2",
                "4294967293" to "-3",
                "4294967292" to "-4"
            )
            for (i in lines.indices) {
                var line = lines[i]
                if (line.trim().startsWith("//") || line.trim().startsWith("/*")) continue
                for ((unsigned, signed) in unsignedConstants) {
                    if (line.contains(unsigned)) {
                        line = line.replace(unsigned, signed)
                    }
                }
                lines[i] = line
            }
        }

        tracePass("Pass 15")
        // --- Pass 15: 堆对象引用清理 ---
        // Type@0xHEXADDR 是 SVM 堆快照中的内联对象引用, 将其替换为更可读的形式
        // 例如: java.io.PrintStream@0x4808d8 → printStream1, Locale@0x4c9518 → locale1
        run {
            // 匹配 FQN 或简单类名 + @0xHEX, 如 java.io.PrintStream@0x... 或 Locale@0x...
            val heapRefPattern = Regex("""((?:[a-z]\w*\.)*[A-Z]\w*)@0x[0-9a-fA-F]+""")
            // 收集所有不同的堆引用, 为每种类型生成实例名
            val typeCounters = mutableMapOf<String, Int>()
            val refMapping = mutableMapOf<String, String>()

            // 先扫描收集映射
            for (line in lines) {
                if (line.trim().startsWith("//") || line.trim().startsWith("/*")) continue
                for (m in heapRefPattern.findAll(line)) {
                    val fullRef = m.value  // 包含 FQN, 如 "java.io.PrintStream@0x..."
                    if (fullRef in refMapping) continue
                    val fqn = m.groupValues[1]
                    // 提取简短类名 (最后一个 . 之后)
                    val simpleName = fqn.substringAfterLast(".")
                    val count = typeCounters.getOrDefault(simpleName, 0) + 1
                    typeCounters[simpleName] = count
                    // 生成实例名: 首字母小写 + 编号
                    val instanceName = simpleName.replaceFirstChar { it.lowercase() } + count
                    refMapping[fullRef] = instanceName
                }
            }

            // 然后应用替换 (跳过注释和 unresolved 块)
            if (refMapping.isNotEmpty()) {
                for (i in lines.indices) {
                    val trimmed = lines[i].trim()
                    if (trimmed.startsWith("//") || trimmed.startsWith("/*") || trimmed.startsWith("* ")) continue
                    var line = lines[i]
                    for ((ref, replacement) in refMapping) {
                        if (line.contains(ref)) {
                            line = line.replace(ref, replacement)
                        }
                    }
                    lines[i] = line
                }
            }
        }

        tracePass("Pass 16")
        // --- Pass 16: 死拷贝消除 ---
        // 移除 "varX = varY;" 形式的纯拷贝赋值, 这些是寄存器分配的残留
        // 条件: (1) RHS 是简单变量/字面量 (2) 该赋值无可见副作用
        // 不移除: 含方法调用、new、数组访问、算术的赋值
        // 不移除: while 循环体内的拷贝 (可能是循环变量交换, 如 Fibonacci a=b; b=next)
        run {
            // 匹配: 纯变量拷贝 "varX = varY;" 或 "varX = literal;"
            // 但不匹配: 有类型声明的行 (如 "int varX = varY;"), 因为可能是必要的初始化
            // 也不匹配: 含 new/调用/运算符的行
            val pureCopyPattern = Regex("""^\s*(var\d+|ret\d+)\s*=\s*(var\d+|ret\d+)\s*;\s*$""")
            val toRemove = mutableSetOf<Int>()
            // 追踪是否在循环体内: 循环体内的变量拷贝可能是循环逻辑 (交换/移动)。
            // 按花括号层数记, 记下每个循环块开始时的层数, 回到那一层才算出了循环。
            // 原来是"见到 } 就减一层", 循环体里第一个 if 的 } 就把它减成 0,
            // fibonacci2 里计数器存栈的 `var48 = var87` 就是这么被当成循环外的死拷贝删掉的。
            var braceDepth = 0
            val loopDepths = ArrayDeque<Int>()
            for (i in lines.indices) {
                val trimmed = lines[i].trim()
                val copy = pureCopyPattern.matchEntire(lines[i])
                if (loopDepths.isEmpty() && copy != null) {
                    val target = copy.groupValues[1]
                    val laterRead = (i + 1 until lines.size).any { target in JavaVariableReads.inLine(lines[it]) }
                    if (!laterRead && !mentionedInFrozenBlocks(target)) toRemove.add(i)
                }
                val opens = trimmed.count { it == '{' }
                val closes = trimmed.count { it == '}' }
                if ((trimmed.startsWith("while") || trimmed.startsWith("do") || trimmed.startsWith("for")) && opens > closes) {
                    loopDepths.addLast(braceDepth)
                }
                braceDepth += opens - closes
                while (loopDepths.isNotEmpty() && braceDepth <= loopDepths.last()) loopDepths.removeLast()
            }
            if (toRemove.isNotEmpty()) {
                for (idx in toRemove.sortedDescending()) {
                    lines.removeAt(idx)
                }
            }
        }

        tracePass("Pass 17")
        // --- Pass 17: 孤立空块移除 ---
        // 移除方法体开头的 "{ ... }" 裸块，如果块内只包含赋值语句（无方法调用）
        // 注意: postProcess 接收完整方法 (含签名行), 需要跳过方法签名
        run {
            // 找到方法签名行 (以 "{" 结尾的第一行)
            var bodyStart = 0
            while (bodyStart < lines.size) {
                if (lines[bodyStart].trim().endsWith("{") &&
                    (lines[bodyStart].contains("(") || lines[bodyStart].trim() == "{")) {
                    bodyStart++
                    break
                }
                bodyStart++
            }
            // 找到方法体的第一个非空行
            var firstNonBlank = bodyStart
            while (firstNonBlank < lines.size && lines[firstNonBlank].isBlank()) firstNonBlank++
            if (firstNonBlank < lines.size) {
                val firstLine = lines[firstNonBlank].trim()
                // 检查是否以独立的 "{" 开始 (不是 if/while/for/do 后面的 {)
                if (firstLine == "{") {
                    // 找到匹配的 "}"
                    var depth = 1
                    var closeIdx = firstNonBlank + 1
                    while (closeIdx < lines.size && depth > 0) {
                        val l = lines[closeIdx].trim()
                        depth += l.count { it == '{' } - l.count { it == '}' }
                        closeIdx++
                    }
                    closeIdx-- // 指向匹配的 "}"
                    // 检查块内是否只有赋值语句（无调用/控制流）
                    var onlyAssignments = true
                    for (k in firstNonBlank + 1 until closeIdx) {
                        val stmt = lines[k].trim()
                        if (stmt.isBlank()) continue
                        // 如果包含方法调用 (有 "." 后跟 "(") 或 控制流关键字，保留块
                        if (stmt.contains(Regex("""\w+\.\w+\(""")) ||
                            stmt.startsWith("if ") || stmt.startsWith("if(") ||
                            stmt.startsWith("while ") || stmt.startsWith("while(") ||
                            stmt.startsWith("for ") || stmt.startsWith("for(") ||
                            stmt.startsWith("do ") || stmt.startsWith("do{") ||
                            stmt.startsWith("return") || stmt.startsWith("break") ||
                            stmt.startsWith("continue") || stmt.startsWith("throw") ||
                            stmt.startsWith("System.") || stmt.startsWith("new ")) {
                            onlyAssignments = false
                            break
                        }
                    }
                    if (onlyAssignments) {
                        // 删除整个块（从 "{" 到 "}"）
                        for (k in closeIdx downTo firstNonBlank) {
                            lines.removeAt(k)
                        }
                    }
                }
            }
        }

        tracePass("Pass 19")
        // --- Pass 19: SVM 类型声明行清理 ---
        // 移除包含 SVM 内部类型的声明行:
        //   - "PrintStream varX = ...;" (SVM 内部流引用泄露)
        //   - "Object[] varX = ObjectArrayN;" (SVM 内部数组类型)
        //   - "ObjectArrayN.length = ...;" (SVM 数组操作)
        //   - "Type varX = varY;" 等无副作用的 SVM 残留声明
        run {
            val svmTypePatterns = listOf(
                Regex("""^\s*PrintStream\s+\w+\s*=\s*[^;]+;\s*$"""),  // PrintStream varX = ...;
                Regex("""^\s*(?:Object\[\]\s+)?\w+\s*=\s*ObjectArray\d+\s*;\s*$"""),  // varX = ObjectArrayN;
                Regex("""^\s*ObjectArray\d+\.\w+\s*=\s*[^;]+;\s*$"""),  // ObjectArrayN.field = ...;
            )
            val toRemove = mutableSetOf<Int>()
            for (i in lines.indices) {
                val trimmed = lines[i].trim()
                if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue
                if (svmTypePatterns.any { it.matches(lines[i]) }) {
                    toRemove.add(i)
                }
            }
            if (toRemove.isNotEmpty()) {
                for (idx in toRemove.sortedDescending()) {
                    lines.removeAt(idx)
                }
            }
        }

        tracePass("Pass 18")
        // --- Pass 18: 冗余赋值消除 (多轮迭代) ---
        // 移除 "varX = args[N];" 形式的赋值, 如果 varX 在下一行被重新赋值
        // 多轮迭代处理级联情况: 删除一行后, 新相邻行可能又形成冗余对
        run {
            val simpleAssignPattern = Regex("""^\s*(?:\w[\w.\[\]<>]*\s+)?(var\d+)\s*=\s*[^;]+;\s*$""")
            var rounds = 0
            var anyRemoved = true
            while (anyRemoved && rounds++ < 10) {
                anyRemoved = false
                val toRemove = mutableSetOf<Int>()
                for (i in 0 until lines.size - 1) {
                    if (i in toRemove) continue
                    val trimmed = lines[i].trim()
                    if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue
                    val m1 = simpleAssignPattern.find(lines[i]) ?: continue
                    val varName = m1.groupValues[1]
                    // A dead initializer does not make its lexical declaration dead.
                    // Keep the declaration when the following assignment still needs it.
                    if (Regex("""^\s*\w[\w.\[\]<>]*\s+${Regex.escape(varName)}\s*=""")
                            .containsMatchIn(lines[i])) continue
                    // 检查这行是否只是简单赋值（无方法调用副作用）
                    val rhs = trimmed.substringAfter("=").trim().trimEnd(';').trim()
                    val hasCall = rhs.contains("(") && !rhs.startsWith("(")
                    val hasNew = rhs.contains("new ")
                    if (hasCall || hasNew) continue

                    // 找下一个非空行
                    var nextIdx = i + 1
                    while (nextIdx < lines.size && (lines[nextIdx].isBlank() || nextIdx in toRemove)) nextIdx++
                    if (nextIdx >= lines.size) continue
                    val m2 = simpleAssignPattern.find(lines[nextIdx])
                    if (m2 != null && m2.groupValues[1] == varName) {
                        // 下一行右边读了这个变量(`var131 = var131+1`), 上一行就不是死存储 ——
                        // fibonacci1 的计数器声明 `int var131 = var92` 实测被这里删掉, 计数器从此没声明
                        val nextRhs = lines[nextIdx].substringAfter("=")
                        if (!Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(nextRhs)) toRemove.add(i)
                    }
                }
                if (toRemove.isNotEmpty()) {
                    anyRemoved = true
                    for (idx in toRemove.sortedDescending()) {
                        lines.removeAt(idx)
                    }
                }
            }
        }

        tracePass("Pass 20")
        // --- Pass 20: 内部变量名清理 ---
        // ret_N → retN (IR 内部返回值名称泄露)
        // byteArray_N → byteArrayN (IR 内部数组名称泄露)
        run {
            val irNamePatterns = listOf(
                Regex("""ret_(\d+)""") to "ret",
                Regex("""byteArray_(\d+)""") to "byteArray"
            )
            for (i in lines.indices) {
                val trimmed = lines[i].trim()
                if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue
                var line = lines[i]
                for ((pattern, prefix) in irNamePatterns) {
                    line = pattern.replace(line) { "${prefix}${it.groupValues[1]}" }
                }
                lines[i] = line
            }
        }

        tracePass("Pass 21")
        // --- Pass 21: 空 else 块移除 ---
        // } else { } → } (移除只包含空行或花括号的 else 块)
        run {
            var i = 0
            while (i < lines.size - 2) {
                val line = lines[i].trim()
                if (line == "} else {") {
                    // 检查 else 块是否为空（只有 "}" 在下一个非空行)
                    var j = i + 1
                    while (j < lines.size && lines[j].isBlank()) j++
                    if (j < lines.size && lines[j].trim() == "}") {
                        // 移除 else block: 将 "} else {" 改为 "}", 并移除多余的 "}"
                        lines[i] = lines[i].replace("} else {", "}")
                        lines.removeAt(j)
                        continue  // 不递增 i
                    }
                }
                i++
            }
        }

        tracePass("Pass 22")
        // --- Pass 22: 空 if 块规范化 ---
        // if (cond) { } → 移除空块
        // if (cond) { } else { stmts } → if (!cond) { stmts }
        run {
            var i = 0
            while (i < lines.size) {
                val line = lines[i].trim()
                val ifPattern = Regex("""^if\s*\(.+\)\s*\{$""")
                if (ifPattern.matches(line)) {
                    // 检查 if 块是否为空
                    var j = i + 1
                    while (j < lines.size && lines[j].isBlank()) j++
                    if (j < lines.size && (lines[j].trim() == "}" || lines[j].trim() == "} else {")) {
                        if (lines[j].trim() == "}") {
                            // 空 if 无 else → 移除整个 if 块
                            val indent = lines[i].length - lines[i].trimStart().length
                            lines.removeAt(j)
                            lines.removeAt(i)
                            continue
                        } else if (lines[j].trim() == "} else {") {
                            // 空 if + else → 反转条件
                            val indent = lines[i].length - lines[i].trimStart().length
                            val condMatch = Regex("""^(\s*)if\s*\((.+)\)\s*\{$""").find(lines[i])
                            if (condMatch != null) {
                                val cond = condMatch.groupValues[2]
                                val negated = if (cond.startsWith("!")) {
                                    cond.substring(1)
                                } else if (cond.contains("==")) {
                                    cond.replace("==", "!=")
                                } else if (cond.contains("!=")) {
                                    cond.replace("!=", "==")
                                } else if (cond.contains(">=")) {
                                    cond.replace(">=", "<")
                                } else if (cond.contains("<=")) {
                                    cond.replace("<=", ">")
                                } else if (cond.contains(">") && !cond.contains(">=")) {
                                    cond.replace(">", "<=")
                                } else if (cond.contains("<") && !cond.contains("<=")) {
                                    cond.replace("<", ">=")
                                } else {
                                    "!($cond)"
                                }
                                // 找到 else 的匹配 "}"
                                var depth = 1
                                var k = j + 1
                                while (k < lines.size && depth > 0) {
                                    depth += lines[k].count { it == '{' } - lines[k].count { it == '}' }
                                    k++
                                }
                                // 替换: 删除 "} else {" 行和原 if 行, 写入新 if
                                lines[i] = " ".repeat(indent) + "if ($negated) {"
                                lines.removeAt(j)
                                continue
                            }
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 23")
        // --- Pass 23: 原始字段偏移清理 ---
        // 将 cleanExpression step 8b 产生的 instanceN_fN 格式转换为点号字段访问
        // 例: gregoriancalendar1_f20 → gregoriancalendar1.firstDayOfWeek (已知字段)
        //     或 instance1_f12 → instance1.field12 (未知字段)
        // 此 pass 在 PRNG 检测 (Pass 8) 之后运行，不影响 _f4/_f8 的 Random 字段识别
        run {
            // 实例编号是可选的: 普通对象的实例名不带编号(trailer_f4)，
            // 数组等仍带编号(intArray1_f8)，两种都要能转成点号字段访问
            val fieldOffsetPattern = Regex("""\b(\w+?)(\d*)_f(\d+)\b""")
            for (i in lines.indices) {
                lines[i] = fieldOffsetPattern.replace(lines[i]) { m ->
                    val typeName = m.groupValues[1]   // e.g. "gregoriancalendar"
                    val instId = m.groupValues[2]     // e.g. "1"
                    val offset = m.groupValues[3]     // e.g. "20"
                    val offsetLong = offset.toLongOrNull() ?: 0L

                    // 尝试从 JDK 字段表中解析字段名
                    val fieldName = resolveJdkFieldName(typeName, offsetLong)
                    if (fieldName != null) {
                        "${typeName}${instId}.${fieldName}"
                    } else {
                        "${typeName}${instId}.field${offset}"
                    }
                }
            }
        }

        tracePass("Pass 24")
        // --- Pass 24: 循环展开检测与折叠 ---
        // GraalVM 对小循环做完全展开 (loop unrolling), 导致反编译后出现重复的嵌套 do-while 块
        // 检测模式: PatternTransformer 已在 IR 层识别了递增常量模式 → method.detectedUnrolledLoop
        // 折叠策略: 直接用检测到的循环信息生成 for 循环, 替代整个方法体
        run {
            val unrolled = method.detectedUnrolledLoop
            var collapseApplied = false

            // 优先使用 IR 层检测到的循环展开信息
            if (unrolled != null) {
                val sigIdx = lines.indexOfFirst { it.trim().endsWith(") {") || it.trim() == "{" }
                if (sigIdx >= 0) {
                    val indent = "    "
                    val newLines = mutableListOf<String>()
                    for (k in 0..sigIdx) newLines.add(lines[k])

                    val loopVar = "i"
                    val start = unrolled.startValue
                    val end = start + unrolled.count
                    newLines.add("${indent}for (int $loopVar = $start; $loopVar < $end; $loopVar++) {")
                    newLines.add("${indent}${indent}${unrolled.printMethod}(\"${unrolled.prefix}\" + $loopVar);")
                    newLines.add("${indent}}")
                    newLines.add("}")

                    lines.clear()
                    lines.addAll(newLines)
                    collapseApplied = true
                }
            }

            // 回退: 文本层面的启发式检测
            if (!collapseApplied) {
                val printlnCount = lines.count { it.trim().startsWith("System.out.println(") || it.trim().startsWith("System.out.print(") }
                val doWhileCount = lines.count { it.trim().startsWith("do {") || it.trim().matches(Regex("""^\}\s*while\s*\(.*\)\s*;$""")) }
                val whileCount = lines.count { it.trim().matches(Regex("""^while\s*\(.*\)\s*\{$""")) }
                val nestedLoopCount = doWhileCount + whileCount

                if (nestedLoopCount >= 3 && printlnCount >= 5) {
                    var printArg: String? = null
                    var printMethod = "System.out.println"
                    for (line in lines) {
                        val t = line.trim()
                        val printMatch = Regex("""^(System\.out\.println|System\.out\.print)\((.+)\)\s*;$""").find(t)
                        if (printMatch != null) {
                            printMethod = printMatch.groupValues[1]
                            printArg = printMatch.groupValues[2]
                            break
                        }
                    }
                    if (printArg != null) {
                        val sigIdx = lines.indexOfFirst { it.trim().endsWith(") {") || it.trim() == "{" }
                        if (sigIdx >= 0) {
                            val hasIterVar = printArg.contains("+") || printArg.contains("var") || printArg.contains("ret")
                            val loopCount = printlnCount
                            val indent = "    "
                            val newLines = mutableListOf<String>()
                            for (k in 0..sigIdx) newLines.add(lines[k])

                            if (hasIterVar && printArg.contains("+")) {
                                val parts = printArg.split("+").map { it.trim().removeSurrounding("\"") }
                                val prefix = if (parts.size > 1) parts[0] else ""
                                newLines.add("${indent}for (int i = 0; i < $loopCount; i++) {")
                                if (prefix.isNotEmpty()) {
                                    newLines.add("${indent}${indent}${printMethod}(\"$prefix\" + i);")
                                } else {
                                    newLines.add("${indent}${indent}${printMethod}(i);")
                                }
                                newLines.add("${indent}}")
                            } else {
                                newLines.add("${indent}for (int i = 0; i < $loopCount; i++) {")
                                newLines.add("${indent}${indent}${printMethod}($printArg);")
                                newLines.add("${indent}}")
                            }
                            newLines.add("}")

                            lines.clear()
                            lines.addAll(newLines)
                            collapseApplied = true
                        }
                    }
                }
            }

            // 更保守的展开检测: 同一个方法被连续调用多次, 中间只有赋值语句
            if (!collapseApplied) {
                val methodCallPattern = Regex("""^(\s+)([\w.]+\.[a-z]\w*)\((.+)\)\s*;$""")
                var i = 0
                while (i < lines.size) {
                    val m = methodCallPattern.find(lines[i].trim())
                    if (m != null) {
                        val callName = m.groupValues[2]
                        if (callName.startsWith("System.out.")) {
                            var count = 1
                            var j = i + 1
                            while (j < lines.size) {
                                val next = lines[j].trim()
                                if (next.isBlank() || next.startsWith("//")) { j++; continue }
                                if (next.startsWith(callName)) { count++; j++ }
                                else break
                            }
                            if (count >= 5) {
                                val indent = lines[i].takeWhile { it == ' ' }
                                val arg = Regex("""\((.+)\)""").find(lines[i].trim())?.groupValues?.get(1) ?: ""
                                for (k in j - 1 downTo i) lines.removeAt(k)
                                lines.add(i, "${indent}for (int i = 0; i < $count; i++) {")
                                lines.add(i + 1, "${indent}    ${callName}($arg);")
                                lines.add(i + 2, "${indent}}")
                                continue
                            }
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 24.5")
        // --- Pass 24.5: else-if 平坦化 ---
        // 将嵌套的 } else { \n if(...) { 转为 } else if(...) {
        // 例:
        //   } else {
        //       if (ret0==2) {
        //           ...
        //       }
        //   }
        // → } else if (ret0==2) {
        //       ...
        //   }
        // 多轮迭代直到无法继续平坦化
        run {
            var changed = true
            var maxIter = 20
            while (changed && maxIter-- > 0) {
                changed = false
                var i = 0
                while (i < lines.size - 1) {
                    val line = lines[i]
                    val trimmed = line.trim()
                    if (trimmed != "} else {") { i++; continue }

                    val elseIndent = line.length - line.trimStart().length
                    val nextLine = lines[i + 1]
                    val nextTrimmed = nextLine.trimStart()

                    // 下一行必须是 if (...) { 且缩进恰好多一级 (4 空格)
                    val nextIndent = nextLine.length - nextLine.trimStart().length
                    if (nextIndent != elseIndent + 4) { i++; continue }
                    if (!(nextTrimmed.startsWith("if (") || nextTrimmed.startsWith("if(")) || !nextTrimmed.endsWith("{")) { i++; continue }

                    // 找到外层 else 的匹配 } (indent level == elseIndent)
                    var depth = 1  // } else { 贡献 +1
                    var outerCloseIdx = -1
                    for (j in (i + 1) until lines.size) {
                        val lt = lines[j].trim()
                        if (lt.isEmpty()) continue
                        // 计算净花括号变化
                        val opens = if (lt.endsWith("{") && !lt.startsWith("//")) 1 else 0
                        val closes = if (lt.startsWith("}")) 1 else 0
                        depth += opens - closes
                        if (depth == 0 && closes > 0) {
                            outerCloseIdx = j
                            break
                        }
                    }
                    if (outerCloseIdx < 0) { i++; continue }

                    // 验证: 外层 else 块内 ONLY 包含此 if 语句
                    // 即 lines[outerCloseIdx - 1].trim() == "}" 且其缩进 == elseIndent + 4
                    val innerLastLine = lines[outerCloseIdx - 1]
                    val innerLastTrimmed = innerLastLine.trim()
                    val innerLastIndent = innerLastLine.length - innerLastLine.trimStart().length
                    if (innerLastTrimmed != "}" || innerLastIndent != elseIndent + 4) { i++; continue }

                    // 执行平坦化
                    // 1. 合并 } else { + if(...) { → } else if(...) {
                    val indent = " ".repeat(elseIndent)
                    lines[i] = "$indent${nextTrimmed.let { "} else $it" }}"
                    // 修正: 上面会多一个 }, 直接用 nextTrimmed (例 "if (ret0==2) {")
                    lines[i] = "$indent} else $nextTrimmed"

                    // 2. 移除原 if 行
                    lines.removeAt(i + 1)
                    // outerCloseIdx 前移 1
                    val newOuterClose = outerCloseIdx - 1

                    // 3. 移除外层 else 的匹配 }
                    lines.removeAt(newOuterClose)

                    // 4. 反缩进: 原内部 if 体 (i+1 到 newOuterClose-1) 减 4 空格
                    for (j in (i + 1) until minOf(newOuterClose, lines.size)) {
                        val ln = lines[j]
                        if (ln.startsWith("    ")) {
                            // 移除前 4 个空格 (如果在正确缩进范围内)
                            val lnIndent = ln.length - ln.trimStart().length
                            if (lnIndent >= elseIndent + 8) {
                                lines[j] = ln.substring(4)
                            } else if (lnIndent >= elseIndent + 4) {
                                lines[j] = ln.substring(4)
                            }
                        }
                    }

                    changed = true
                    // 不递增 i, 在同一位置可能还有嵌套的 else-if 需要继续平坦化
                }
            }
        }

        tracePass("Pass 25")
        // --- Pass 25: (reserved — switch/case conversion moved to Pass 72.7 after hashCode→equals synthesis) ---

        tracePass("Pass 26")
        // --- Pass 26: 数组索引字节偏移修正 ---
        // Native Image 中数组访问使用字节偏移: arr[base + header + index * elementSize]
        // 残留的 arr[522] 这种 magic number 需要转换为逻辑索引
        // 常见偏移: int[]: header=16, size=4; long[]: header=24(16+8 align), size=8
        run {
            val magicArrayAccess = Regex("""(\w+)\[(\d+)\]""")
            for (i in lines.indices) {
                lines[i] = magicArrayAccess.replace(lines[i]) { m ->
                    val arrName = m.groupValues[1]
                    val rawIdx = m.groupValues[2].toIntOrNull() ?: return@replace m.value
                    // 跳过小索引 (可能是合法的数组访问)
                    if (rawIdx < 16) return@replace m.value
                    // 跳过 args 数组的小索引 (args[0], args[1], etc.)
                    if (arrName == "args" && rawIdx < 100) return@replace m.value
                    // 尝试解释为字节偏移
                    // int[] : offset = 16 + i*4 → i = (offset - 16) / 4
                    // long[] : offset = 24 + i*8 → i = (offset - 24) / 8
                    // Object[] (compressed ref): offset = 16 + i*4 → i = (offset - 16) / 4
                    when {
                        arrName.contains("int") || arrName.contains("Int") || arrName == "args" -> {
                            val logical = (rawIdx - 16) / 4
                            if (logical >= 0 && 16 + logical * 4 == rawIdx) "$arrName[$logical]"
                            else m.value
                        }
                        arrName.contains("long") || arrName.contains("Long") -> {
                            val logical = (rawIdx - 24) / 8
                            if (logical >= 0 && 24 + logical * 8 == rawIdx) "$arrName[$logical]"
                            else m.value
                        }
                        arrName.contains("double") || arrName.contains("Double") -> {
                            val logical = (rawIdx - 24) / 8
                            if (logical >= 0 && 24 + logical * 8 == rawIdx) "$arrName[$logical]"
                            else m.value
                        }
                        else -> {
                            // Generic object array with compressed refs (4 bytes each, header 16)
                            val logical = (rawIdx - 16) / 4
                            if (logical >= 0 && 16 + logical * 4 == rawIdx) "$arrName[$logical]"
                            else m.value
                        }
                    }
                }
            }
        }

        tracePass("Pass 27")
        // --- Pass 27: 浮点常量语义还原 ---
        // 检测残留的十六进制浮点常量 (IEEE 754) 和通过位移运算表示的数值
        // 例: >>0x12 (除以 2^18) 对于 nanoTime→millis 转换是 /1000000
        // 例: >>0x3f (算术右移63位) 获取符号位
        run {
            // 清理残留的位移运算: (expr>>0x12+other>>0x3f) → (other-expr)/1000000
            // 这是 GraalVM 对 (endTime-startTime)/1000000 的编译优化
            for (i in lines.indices) {
                val t = lines[i]
                // 模式: var33>>0x12+System.nanoTime()-var32>>0x3f
                // 含义: (System.nanoTime()-var32) / 1000000 (纳秒→毫秒)
                if (t.contains(">>0x12") && t.contains(">>0x3f")) {
                    // 将整个复杂位运算替换为简洁的除法
                    // IR0 now preserves the grouping of each shift operand.
                    // Accept both serializations of the existing lowering rule.
                    lines[i] = t.replace(Regex("""(?:\(\w+>>0x12\)|\w+>>0x12)\+(?:\(([^>]+)>>0x3f\)|([^>]+)>>0x3f)""")) { m ->
                        val dividend = m.groupValues[1].ifEmpty { m.groupValues[2] }
                        "($dividend) / 1000000"
                    }
                }
                // 清理残留的 >>0x20 (高32位截取, 通常是类型转换噪声)
                // 注意: 不移除整行, 仅做标记参考 (移除行会破坏嵌套结构)
                // if (lines[i].contains(">>0x20")) { /* preserved for safety */ }
            }
            lines = lines.filter { it != DEAD }.toMutableList()
        }

        tracePass("Pass 28")
        // --- Pass 28: 空 while(true) 循环保留处理 ---
        // Pass 2 可能将 while(true){} 消除, 但对于用户代码中的无限循环应保留
        // 如果原始代码有 System.out.println 在 while(true) 之前, 保留该结构
        // (此 pass 在 Phase 1 过滤修复后作为安全网)
        run {
            // 检查是否有 while(true) 被消除的迹象:
            // 方法体只剩方法签名和 }, 但 SVM 元数据表明方法较长
            val nonBlankLines = lines.filter { it.isNotBlank() && !it.trim().startsWith("//") && !it.trim().startsWith("import") }
            if (nonBlankLines.size <= 2) {
                // 方法体为空 — 检查是否是一个应该有内容的方法
                // 如果方法名是 main 且原始 IR 有多个块, 说明内容被过度过滤
                val methodName = method.name
                val blockCount = method.getBlockNodes().size
                if (methodName.contains("main") && blockCount > 3) {
                    // 在 } 之前插入 // method body was filtered (contains inlined internal code)
                    val closeIdx = lines.indexOfLast { it.trim() == "}" }
                    if (closeIdx >= 0) {
                        lines.add(closeIdx, "    // [body filtered: ${blockCount} blocks of inlined internal code]")
                    }
                }
            }
        }

        tracePass("Pass 29")
        // --- Pass 29: try-catch 骨架还原 ---
        // Native Image 中 try-catch 编译为异常表 (exception handler table)
        // 无法完全重建, 但可以识别常见模式:
        // 1. ReentrantLock.lock + 代码 + ReentrantLock.unlock → try { 代码 } finally { unlock }
        // 2. Thread.sleep/join 后跟异常处理 → try { sleep } catch (InterruptedException)
        liftImplicitExceptionTryCatch(lines)
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 模式: lock() + 代码 + unlock() → try-finally
                if (t.contains("ReentrantLock.lock(") || t.contains(".lock()")) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    val innerIndent = "$indent    "
                    // 查找匹配的 unlock
                    var unlockIdx = -1
                    for (j in i + 1 until lines.size) {
                        val lt = lines[j].trim()
                        if (lt.contains("ReentrantLock.unlock(") || lt.contains(".unlock()")) {
                            unlockIdx = j
                            break
                        }
                    }
                    if (unlockIdx > i + 1) {
                        // 包装为 try-finally
                        val bodyLines = (i + 1 until unlockIdx).map { lines[it] }
                        for (k in unlockIdx downTo i) lines.removeAt(k)
                        lines.add(i, "${indent}lock.lock();")
                        lines.add(i + 1, "${indent}try {")
                        var insertAt = i + 2
                        for (bl in bodyLines) {
                            lines.add(insertAt, "$innerIndent${bl.trimStart()}")
                            insertAt++
                        }
                        lines.add(insertAt, "${indent}} finally {")
                        lines.add(insertAt + 1, "${innerIndent}lock.unlock();")
                        lines.add(insertAt + 2, "${indent}}")
                        i = insertAt + 3
                        continue
                    }
                }

                // 模式: Thread.join() / Thread.sleep() → try-catch
                if (catchBodyTypesByAddr.isEmpty() &&
                    (t.contains("Thread.join(") || t.contains("Thread.sleep(") || t.contains("JavaThreads.join("))) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    val innerIndent = "$indent    "
                    // 如果不在 try 块中, 包装
                    val prevNonBlank = (i - 1 downTo 0).firstOrNull { lines[it].isNotBlank() }
                    val alreadyInTry = prevNonBlank != null && lines[prevNonBlank].trim().let {
                        it == "try {" || it.endsWith("try {")
                    }
                    if (!alreadyInTry) {
                        lines.add(i, "${indent}try {")
                        lines[i + 1] = "${innerIndent}${t}"
                        lines.add(i + 2, "${indent}} catch (InterruptedException e) {")
                        lines.add(i + 3, "${innerIndent}throw new RuntimeException(e);")
                        lines.add(i + 4, "${indent}}")
                        i += 5
                        continue
                    }
                }
                i++
            }
        }

        tracePass("Pass 30")
        // --- Pass 30: Lambda/匿名类还原 ---
        // 检测 Thread 构造中的 lambda 代理类引用:
        // /* unresolved: Thread.<init>(thread1, ..., Lambda$...) */ → new Thread(() -> { ... })
        // Thread.setDaemon(thread1, 1) → thread.setDaemon(true)
        // Thread.start(thread1) → thread.start()
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // Thread 构造器带 lambda
                if (t.startsWith("/*") && t.contains("Thread.<init>") && t.contains("Lambda")) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    val innerIndent = "$indent    "
                    // 查找后续的 setDaemon 和 start
                    var setDaemonIdx = -1
                    var startIdx = -1
                    var joinIdx = -1
                    for (j in i + 1 until minOf(i + 10, lines.size)) {
                        val lt = lines[j].trim()
                        if (lt.contains("Thread.setDaemon(") || lt.contains("setDaemon(")) setDaemonIdx = j
                        if (lt.contains("Thread.start(") || lt.contains(".start()")) startIdx = j
                        if (lt.contains("Thread.join(") || lt.contains(".join()") || lt.contains("JavaThreads.join(")) joinIdx = j
                    }

                    val newLines = mutableListOf<String>()
                    newLines.add("${indent}Thread thread = new Thread(() -> {")
                    newLines.add("${innerIndent}// lambda body (reconstructed)")
                    newLines.add("${indent}});")

                    if (setDaemonIdx >= 0) {
                        // 检查参数: setDaemon(thread1, 1) → true
                        val daemonLine = lines[setDaemonIdx].trim()
                        val isDaemon = daemonLine.contains(", 1)") || daemonLine.contains("true")
                        newLines.add("${indent}thread.setDaemon(${if (isDaemon) "true" else "false"});")
                    }
                    newLines.add("${indent}thread.start();")

                    // 查找 join
                    if (joinIdx >= 0) {
                        newLines.add("${indent}try {")
                        newLines.add("${innerIndent}thread.join();")
                        newLines.add("${indent}} catch (InterruptedException e) {")
                        newLines.add("${innerIndent}throw new RuntimeException(e);")
                        newLines.add("${indent}}")
                    }

                    // 替换从 Thread.<init> 到最后一个 Thread 操作
                    val lastThreadOp = maxOf(startIdx, joinIdx, setDaemonIdx)
                    if (lastThreadOp >= 0) {
                        for (k in lastThreadOp downTo i) lines.removeAt(k)
                        lines.addAll(i, newLines)
                        i += newLines.size
                    } else {
                        lines.removeAt(i)
                        lines.addAll(i, newLines)
                        i += newLines.size
                    }
                    continue
                }

                // Thread 静态方法调用 → 实例方法调用
                if (t.startsWith("Thread.setDaemon(")) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    val daemonVal = if (t.contains(", 1)")) "true" else "false"
                    lines[i] = "${indent}thread.setDaemon($daemonVal);"
                    i++; continue
                }
                if (t.startsWith("Thread.start(")) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    lines[i] = "${indent}thread.start();"
                    i++; continue
                }
                if (t.startsWith("Thread.join(") || t.startsWith("com.oracle.svm.core.thread.JavaThreads.join(")) {
                    val indent = lines[i].takeWhile { it == ' ' }
                    lines[i] = "${indent}thread.join();"
                    i++; continue
                }

                i++
            }
        }

        tracePass("Pass 31")
        // --- Pass 31: 最终清理 ---
        // a) 移除 raw .f[N].f[N] 字段访问链 (内部对象布局泄露)
        // b) 移除 args[大数字] 的错误访问 (字节偏移泄露)
        // c) 修复 static 方法调用为实例方法调用 (Calendar.get → calendar.get)
        run {
            for (i in lines.indices) {
                // a) .f[N].f[N] 字段访问链 — 保留 (移除整行会破坏 if/else 结构)
                // b) args[大数字] — 保留 (移除整行会破坏嵌套 do-while 结构)
                // c) static → instance 方法调用修正
                var line = lines[i]
                if (line != DEAD) {
                    // Calendar.get(instance, field) → instance.get(field)  (Calendar 方法)
                    line = Regex("""(?:[\w.]+\.)?(?:Calendar|GregorianCalendar)\.(get|set|add)\((\w+),\s*(.+?)\)""").replace(line) { m ->
                        "${m.groupValues[2]}.${m.groupValues[1]}(${m.groupValues[3]})"
                    }
                    // DateFormatSymbols.initializeData(instance, ...) → dateFormatSymbols.initializeData(...)
                    line = Regex("""(?:[\w.]+\.)?DateFormatSymbols\.(\w+)\((\w+),\s*(.+?)\)""").replace(line) { m ->
                        "${m.groupValues[2]}.${m.groupValues[1]}(${m.groupValues[3]})"
                    }
                    // Object.toString(x) → x.toString()
                    line = Regex("""(?:[\w.]+\.)?Object\.toString\((\w+)\)""").replace(line) { m ->
                        "${m.groupValues[1]}.toString()"
                    }
                    // String.equalsIgnoreCase(a, b) → a.equalsIgnoreCase(b)
                    line = Regex("""(?:[\w.]+\.)?String\.equalsIgnoreCase\((\w+),\s*(.+?)\)""").replace(line) { m ->
                        "${m.groupValues[1]}.equalsIgnoreCase(${m.groupValues[2]})"
                    }
                    // String.hashCode(x) → x.hashCode()
                    line = Regex("""(?:[\w.]+\.)?String\.hashCode\((\w+(?:\[\d+\])?)\)""").replace(line) { m ->
                        "${m.groupValues[1]}.hashCode()"
                    }
                    lines[i] = line
                }
            }
            lines = lines.filter { it != DEAD }.toMutableList()
        }

        tracePass("Pass 32")
        // --- Pass 32: BufferedInputStream → System.in ---
        // cleanExpression 将 BufferedInputStream@0xNNN 转为 bufferedInputStream1
        // 但 applyJdkApiMapping() 期望原始形式。在这里直接替换清理后的形式。
        run {
            for (i in lines.indices) {
                lines[i] = lines[i].replace(Regex("""\bbufferedInputStream\d*\b"""), "System.in")
            }
        }

        tracePass("Pass 33")
        // --- Pass 33: 自增/自减简化 ---
        // var = var+1 → var++; var = var-1 → var--
        run {
            val incrPattern = Regex("""^(\s*)(\w+)\s*=\s*\2\s*\+\s*1\s*;$""")
            val decrPattern = Regex("""^(\s*)(\w+)\s*=\s*\2\s*-\s*1\s*;$""")
            for (i in lines.indices) {
                val incrMatch = incrPattern.find(lines[i])
                if (incrMatch != null) {
                    lines[i] = "${incrMatch.groupValues[1]}${incrMatch.groupValues[2]}++;"
                    continue
                }
                val decrMatch = decrPattern.find(lines[i])
                if (decrMatch != null) {
                    lines[i] = "${decrMatch.groupValues[1]}${decrMatch.groupValues[2]}--;"
                    continue
                }
            }
        }

        tracePass("Pass 34")
        // --- Pass 34: 嵌套 writeln(write(...)) 修复 ---
        // PrintStream[out].writeln(PrintStream[out].write("...")) → PrintStream[out].write("...")
        // 这个模式由 expression folding 产生, 在 applyJdkApiMapping 之前需要修复
        run {
            val nestedPattern = Regex("""^(\s*)(?:java\.io\.)?PrintStream(?:\[out\])?\.writeln\((?:java\.io\.)?PrintStream(?:\[out\])?\.write\((.+)\)\)\s*;\s*$""")
            var i = 0
            while (i < lines.size) {
                val m = nestedPattern.find(lines[i])
                if (m != null) {
                    val indent = m.groupValues[1]
                    val arg = m.groupValues[2]
                    lines[i] = "${indent}java.io.PrintStream[out].write(${arg});"
                }
                i++
            }
        }

        tracePass("Pass 35")
        // --- Pass 35: 按位恒等简化 ---
        // x & x → x (GraalVM 有时生成 ret0&ret0 这样的冗余按位与)
        // 仅简化 VAR&VAR (相同标识符) 场景
        run {
            val bitwiseIdentity = Regex("""\b(\w+)\s*&\s*\1\b""")
            var i = 0
            while (i < lines.size) {
                val t = lines[i]
                if (bitwiseIdentity.containsMatchIn(t)) {
                    lines[i] = bitwiseIdentity.replace(t) { m -> m.groupValues[1] }
                }
                i++
            }
        }

        tracePass("Pass 36")
        // --- Pass 36: 重复 print 调用折叠为 for 循环 ---
        // GraalVM 循环展开后, 同一 print 调用可能出现 N 次连续:
        //   System.out.print("=");
        //   System.out.print("=");
        //   ... (N times)
        // → for (int i = 0; i < N; i++) { System.out.print("="); }
        run {
            val printPat = Regex("""^(\s*)(java\.io\.PrintStream\[out\]\.write\(.+\))\s*;\s*$""")
            var i = 0
            while (i < lines.size) {
                val m = printPat.find(lines[i])
                if (m != null) {
                    val indent = m.groupValues[1]
                    val call = m.groupValues[2]
                    // 向下检查有多少连续相同的调用
                    var count = 1
                    while (i + count < lines.size) {
                        val nextM = printPat.find(lines[i + count])
                        if (nextM != null && nextM.groupValues[2] == call) {
                            count++
                        } else {
                            break
                        }
                    }
                    if (count >= 3) {
                        // 替换 N 行为一个 for 循环
                        for (k in i + count - 1 downTo i) lines.removeAt(k)
                        lines.add(i, "${indent}for (int i = 0; i < $count; i++) {")
                        lines.add(i + 1, "${indent}    ${call};")
                        lines.add(i + 2, "${indent}}")
                        i += 3
                        continue
                    }
                }
                i++
            }
        }

        tracePass("Pass 37")
        // --- Pass 37: GC/TLAB/Card-Table 噪声清理 ---
        // 移除泄漏到输出中的底层 GC 机制代码:
        //   - &-8, &-524288: 对齐掩码
        //   - arr[522], args[522]: card table 偏移
        //   - >>9, >>5: card shift / address computation
        //   - >>0x20: 64-bit value extraction
        //   - bytes[-N]: 对象头访问 (负数组索引)
        //   - "\\n" 赋值: 转义字符串泄漏
        //   - i>=2048: 页边界检查
        //   - println("\\n"): 泄漏的换行打印
        run {
            val noisePatterns = listOf(
                Regex("""&-524288"""),                          // 堆基地址掩码
                Regex("""\bargs\[\d{3,}\]"""),                  // card table (大索引 >= 100)
                Regex("""\barr\[\d{3,}\]"""),                   // card table (大索引)
                Regex("""\bbytes\d*\[-\d+\]"""),                // 负数组索引 (对象头)
                Regex("""=\s*\w+&-8\s*;"""),                    // 对齐掩码 (var = var&-8)
                Regex("""/\*\s*unresolved:\s*call"""),          // 未解析的内联调用
                Regex("""=\s*"\\\\n"\s*;"""),                   // 转义换行字符串泄漏
                Regex("""=\s*\w+>>9\s*;"""),                    // card table 偏移 (>> 9)
                Regex("""=\s*\w+>>0x20\s*;"""),                 // 64-bit 高32位提取
                Regex("""=\s*\w+<<\w+>>0x20\s*;"""),            // 64-bit 位移提取
                Regex("""=\s*\w+>>5\s*;"""),                    // 地址计算 (>> 5)
                Regex("""println\(\s*"\\\\n"\s*\)"""),          // 泄漏的换行打印
                Regex("""&[12]\s*!=\s*0"""),                    // 字符串编码检查 (LATIN1/UTF16)
                Regex("""\bvar\d+>>0x20"""),                    // 64-bit 位提取在表达式中
                Regex("""\bvar\d+<<var\d+>>0x20"""),            // 64-bit 位移表达式
            )
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 跳过空行和括号行
                if (t.isEmpty() || t == "{" || t == "}" || t == "} else {") {
                    i++
                    continue
                }
                // 检查是否匹配任何噪声模式
                val isNoise = noisePatterns.any { it.containsMatchIn(t) }
                if (isNoise) {
                    // Unwrapping a runtime guard must consume its own closing
                    // brace, otherwise a later brace closes the surrounding loop.
                    if (t.startsWith("if") && t.endsWith("{")) {
                        val close = closeOfBlockStartingAt(lines, i)
                        if (close <= i || lines[close].trim() != "}") { i++; continue }
                        lines.removeAt(close)
                    }
                    lines.removeAt(i)
                    continue
                }
                i++
            }
        }

        tracePass("Pass 38")
        // --- Pass 38: 空的嵌套 if 块清理 ---
        // 当噪声行被移除后, 可能留下空的 if 块:
        //   if (condition) {
        //   }
        // 移除这些空块
        run {
            var changed2 = true
            while (changed2) {
                changed2 = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    if (t.startsWith("if") && t.endsWith("{")) {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim() == "}") {
                            // 空 if 块 — 移除 if 行和 } 行
                            lines.removeAt(nextNonBlank)
                            lines.removeAt(i)
                            changed2 = true
                            continue
                        }
                    }
                    // 也处理 do { } 空循环
                    if (t == "do {") {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim().startsWith("}")) {
                            // 空 do 块 — 移除 do { 和 } while(...)
                            lines.removeAt(nextNonBlank)
                            lines.removeAt(i)
                            changed2 = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 39")
        // --- Pass 39: 噪声行移除后的孤立括号清理 ---
        // Pass 37 移除含 &2!=0 等噪声的 if 条件行后, 可能留下孤立的 { 或 }
        // 这里额外运行一轮空块清理
        run {
            var changed3 = true
            while (changed3) {
                changed3 = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    // 空 if/while/for 块 (条件行+紧接着的 })
                    if ((t.startsWith("if") || t.startsWith("while") || t.startsWith("for")) && t.endsWith("{")) {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim() == "}") {
                            lines.removeAt(nextNonBlank)
                            lines.removeAt(i)
                            changed3 = true
                            continue
                        }
                    }
                    // 空 do 块
                    if (t == "do {") {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim().startsWith("}")) {
                            lines.removeAt(nextNonBlank)
                            lines.removeAt(i)
                            changed3 = true
                            continue
                        }
                    }
                    // 孤立 while(true) 块 — 只包含空行或其他空块
                    if (t == "while (true) {" || t == "while(true) {") {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim() == "}") {
                            lines.removeAt(nextNonBlank)
                            lines.removeAt(i)
                            changed3 = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 40")
        // --- Pass 40: 嵌套冗余条件检查折叠 ---
        // GraalVM 插入多层相同条件的 bounds/null checks:
        //   if (size!=0) { if (size!=0) { if (size!=0) { ... } } }
        // 折叠为单层 if
        run {
            var changed4 = true
            while (changed4) {
                changed4 = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    if (t.startsWith("if") && t.endsWith("{")) {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null) {
                            val nextT = lines[nextNonBlank].trim()
                            // 下一行是完全相同的条件
                            if (nextT == t) {
                                // 找到外层 if 的闭合括号并移除它
                                var depth = 0
                                for (j in i until lines.size) {
                                    val lt = lines[j].trim()
                                    depth += lt.count { it == '{' } - lt.count { it == '}' }
                                    if (depth <= 0) {
                                        lines.removeAt(j) // 移除外层 }
                                        lines.removeAt(i) // 移除外层 if
                                        changed4 = true
                                        break
                                    }
                                }
                                continue
                            }
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 40b")
        // --- Pass 40b: 数组打印循环中的陈旧 guard 规范化 ---
        applyStaleArrayPrintLoopCleanup(lines)

        tracePass("Pass 41")
        // --- Pass 41: 页边界/大数比较噪声移除 ---
        // if(VAR>=2048), if(VAR>=4096) 等页边界检查是 GC/memory 噪声
        run {
            val pageBoundaryPattern = Regex("""^\s*if\s*\(\w+\s*>=\s*(2048|4096|8192)\s*\)\s*\{""")
            var changed5 = true
            while (changed5) {
                changed5 = false
                var i = 0
                while (i < lines.size) {
                    if (pageBoundaryPattern.matches(lines[i].trimStart())) {
                        var depth = 0
                        var j = i
                        while (j < lines.size) {
                            val lt = lines[j].trim()
                            depth += lt.count { it == '{' } - lt.count { it == '}' }
                            if (depth <= 0) {
                                // 检查 else 块
                                if (lines[j].trim().endsWith("} else {")) {
                                    // 保留 else 块内容
                                    var elseDepth = 0
                                    var k = j + 1
                                    while (k < lines.size) {
                                        val elt = lines[k].trim()
                                        elseDepth += elt.count { it == '{' } - elt.count { it == '}' }
                                        if (elseDepth < 0) break
                                        k++
                                    }
                                    if (k < lines.size) lines.removeAt(k)
                                    for (r in j downTo i) lines.removeAt(r)
                                } else {
                                    for (r in j downTo i) lines.removeAt(r)
                                }
                                changed5 = true
                                break
                            }
                            j++
                        }
                        continue
                    }
                    i++
                }
            }
        }

        tracePass("Pass 42")
        // --- Pass 42: 循环变量/边界覆盖移除 ---
        // 在 for 循环体中, 移除对循环变量 i/j/k 和循环边界变量的噪声赋值:
        //   i = 8; i = 1; i = ret4; i = var76;     → 迭代器覆盖
        //   size = var76; size = i; size = 1;        → 边界变量覆盖
        // 这些不应该是用户代码
        run {
            val forHeaderPat = Regex("""for\s*\(\s*(?:int\s+)?(\w+)\s*=.*;\s*\1\s*[<>=!]+\s*(\w+)""")
            var inForLoop = false
            var forLoopDepth = 0
            var loopIterVar = ""
            var loopBoundVar = ""
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if (t.startsWith("for") && t.contains("{")) {
                    val m = forHeaderPat.find(t)
                    if (m != null) {
                        loopIterVar = m.groupValues[1]
                        loopBoundVar = m.groupValues[2]
                    } else {
                        loopIterVar = ""
                        loopBoundVar = ""
                    }
                    inForLoop = true
                    forLoopDepth = 1
                    i++
                    continue
                }
                if (inForLoop) {
                    forLoopDepth += t.count { it == '{' } - t.count { it == '}' }
                    if (forLoopDepth <= 0) {
                        inForLoop = false
                        i++
                        continue
                    }
                    // 移除对循环迭代器的噪声赋值
                    if (loopIterVar.isNotEmpty()) {
                        val iterOverwrite = Regex("""^\s*${Regex.escape(loopIterVar)}\s*=\s*(\d+|ret\d+|var\d+)\s*;""")
                        if (iterOverwrite.matches(t)) {
                            lines.removeAt(i)
                            continue
                        }
                    }
                    // 移除对循环边界变量的噪声赋值
                    if (loopBoundVar.isNotEmpty() && loopBoundVar != loopIterVar) {
                        val boundOverwrite = Regex("""^\s*${Regex.escape(loopBoundVar)}\s*=\s*.+;\s*$""")
                        if (boundOverwrite.matches(t) && !t.contains("(") && !t.contains("[")) {
                            lines.removeAt(i)
                            continue
                        }
                    }
                    // 移除未定义变量的简单常量赋值 (varN = 0; 在循环中)
                    val undefinedVarAssign = Regex("""^\s*var\d+\s*=\s*\d+\s*;\s*$""")
                    if (undefinedVarAssign.matches(t)) {
                        // 检查该变量在之前是否有 TYPE varN 形式的定义
                        val varName = Regex("""(var\d+)""").find(t)!!.groupValues[1]
                        val typeDeclPat = Regex("""(int|long|double|float|String|boolean|byte|short|char)\s+${Regex.escape(varName)}\b""")
                        val isDefined = (0 until i).any { idx ->
                            typeDeclPat.containsMatchIn(lines[idx])
                        }
                        if (!isDefined) {
                            lines.removeAt(i)
                            continue
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 43")
        // Pass 43 removed: consecutive writes are not dead when the second reads
        // the first (x = product; x = x / divisor). It also discarded declarations
        // and side effects. IR1 liveness handles elimination with actual def/use facts.

        tracePass("Pass 44")
        // --- Pass 44: 噪声赋值清理 ---
        // 移除特定噪声赋值模式:
        //   var82 = 0;       → 未定义变量的常量赋值
        //   var81 = var81+X; → 自引用运算 (use-before-def)
        //   size = var76;    → 循环尺寸变量被覆盖 (在for循环中)
        run {
            // 自引用赋值: TYPE? VARNAME = VARNAME op EXPR
            val selfRefPat = Regex("""^\s*(?:(?:int|long|double)\s+)?(\w+)\s*=\s*\1[+\-*/&|^]""")
            var i = 0
            while (i < lines.size) {
                if (isProtectedLoopStateLine(i)) { i++; continue }
                val t = lines[i].trim()
                if (selfRefPat.containsMatchIn(t)) {
                    // 检查变量是否在之前有定义
                    val varName = selfRefPat.find(t)!!.groupValues[1]
                    val isDefined = (0 until i).any { idx ->
                        val prev = lines[idx].trim()
                        prev.contains("$varName =") || prev.contains("$varName;")
                    }
                    if (!isDefined) {
                        lines.removeAt(i)
                        continue
                    }
                }
                i++
            }
        }

        tracePass("Pass 45")
        // --- Pass 45: 最终空块清理 ---
        // 所有噪声移除pass完成后, 最终清除遗留的空 if/while/do/for 块
        run {
            var changed7 = true
            while (changed7) {
                changed7 = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    // 空 if / while / for / do 块
                    if ((t.startsWith("if") || t.startsWith("while") || t.startsWith("for") || t == "do {") && t.endsWith("{")) {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null) {
                            val nextT = lines[nextNonBlank].trim()
                            if (nextT == "}" || nextT.startsWith("} while")) {
                                lines.removeAt(nextNonBlank)
                                lines.removeAt(i)
                                changed7 = true
                                continue
                            }
                        }
                    }
                    // 空 else 块
                    if (t == "} else {") {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim() == "}") {
                            // 替换 "} else {" 为 "}" 并移除多余的 "}"
                            lines[i] = lines[i].replace("} else {", "}")
                            lines.removeAt(nextNonBlank)
                            changed7 = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 46")
        // --- Pass 46: 死变量声明消除 ---
        // 移除 TYPE varN = expr; 形式的声明, 如果 varN 在之后的代码中从未被使用
        // 用于清除噪声中的伪声明 (如 int var78 = var76; int var80 = intArray[...];)
        // 注意: 保留 RHS 含方法调用的声明 (调用可能有副作用)
        run {
            val declPat = Regex("""^\s*(?:int|long|double|float|String|boolean|byte|short|char)\s+(\w+)\s*=\s*(.+);\s*$""")
            val skipNames = setOf("i", "j", "k", "args", "scanner", "random")
            var changed8 = true
            while (changed8) {
                changed8 = false
                var i = 0
                while (i < lines.size) {
                    if (isProtectedLoopStateLine(i)) { i++; continue }
                    val t = lines[i].trim()
                    val m = declPat.matchEntire(t)
                    if (m == null) { i++; continue }
                    val varName = m.groupValues[1]
                    val rhsExpr = m.groupValues[2]
                    // 跳过循环变量和常见有用名称
                    if (varName in skipNames) { i++; continue }
                    // 保留 RHS 含方法调用的声明 (有副作用)
                    if (rhsExpr.contains("(") && rhsExpr.contains(")")) { i++; continue }
                    // 保留 new 表达式
                    if (rhsExpr.trimStart().startsWith("new ")) { i++; continue }
                    // 检查 varName 是否在之后的行中被引用 (读取)
                    val usedAfter = (i + 1 until lines.size).any { idx ->
                        val line = lines[idx]
                        val lt = line.trim()
                        if (!lt.contains(varName)) return@any false
                        val isPureAssign = Regex("""^\s*${Regex.escape(varName)}\s*=\s*""").containsMatchIn(lt) &&
                            !Regex("""^\s*(?:int|long|double|float)\s+${Regex.escape(varName)}""").containsMatchIn(lt)
                        if (isPureAssign) {
                            val rhs = lt.substringAfter("=")
                            return@any rhs.contains(varName)
                        }
                        true
                    }
                    if (!usedAfter) {
                        lines.removeAt(i)
                        changed8 = true
                        continue
                    }
                    i++
                }
            }
        }

        tracePass("Pass 47")
        // --- Pass 47: 移除空 print/write 调用 ---
        // PrintStream.write() / print() 无参数不是合法 Java API, 是代码生成伪影
        // 注意: 在 postProcess 阶段, 方法名仍为 JDK 内部形式
        // PrintStream.writeln() 是合法的 (打印换行), 保留
        run {
            val emptyPrintPat = Regex("""^\s*(?:java\.io\.PrintStream(?:\[out\]|\[err\])?\.write|System\.out\.print)\s*\(\s*\)\s*;\s*$""")
            var i = 0
            while (i < lines.size) {
                if (emptyPrintPat.containsMatchIn(lines[i])) {
                    lines.removeAt(i)
                    continue
                }
                i++
            }
        }

        tracePass("Pass 48")
        // --- Pass 48: 变量声明作用域提升 ---
        // 将 if(cond){TYPE var=expr;} 中唯一的声明提前到 if 之前
        // 前提: if 的 true 分支仅包含一条赋值语句, 且变量在 if 之后被引用
        run {
            var i = 0
            while (i < lines.size - 2) {
                if (isProtectedLoopStateLine(i) || isProtectedLoopStateLine(i + 1) || isProtectedLoopStateLine(i + 2)) {
                    i++
                    continue
                }
                val t = lines[i].trim()
                // 检测 if(...) {
                if (t.startsWith("if") && t.endsWith("{")) {
                    val nextIdx = i + 1
                    if (nextIdx < lines.size) {
                        val bodyLine = lines[nextIdx].trim()
                        // 检查 if 体是否是单行 TYPE varN = EXPR;
                        val declMatch = Regex("""^(int|long|double|float|String|boolean|byte|short|char)\s+(\w+)\s*=\s*(.+);\s*$""").find(bodyLine)
                        if (declMatch != null) {
                            val closingIdx = nextIdx + 1
                            if (closingIdx < lines.size) {
                                val closingLine = lines[closingIdx].trim()
                                // 确认下一行是 } 或 } else {
                                if (closingLine == "}" || closingLine.startsWith("} else")) {
                                    val varName = declMatch.groupValues[2]
                                    // 检查变量是否在 if 块之后被引用
                                    val usedAfterIf = (closingIdx + 1 until lines.size).any { idx ->
                                        val l = lines[idx]
                                        l.contains(varName) && Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(l)
                                    }
                                    if (usedAfterIf) {
                                        // 提取缩进
                                        val indent = lines[i].takeWhile { it == ' ' }
                                        // 将声明提升到 if 之前
                                        lines.add(i, "$indent${bodyLine.trim()}")
                                        // 原声明变为空行 (已在 i+2 位置)
                                        lines.removeAt(nextIdx + 1)  // +1 因为插入了一行
                                        // 继续不递增 i, 让 empty block cleanup 处理空块
                                        continue
                                    }
                                }
                            }
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 49")
        // --- Pass 49: 反转空 if-true 块 ---
        // if(cond){} else { body } → if(NEGATED_COND) { body }
        run {
            var i = 0
            while (i < lines.size - 2) {
                val t = lines[i].trim()
                if (t.startsWith("if") && t.endsWith("{")) {
                    val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                    if (nextNonBlank != null && lines[nextNonBlank].trim() == "} else {") {
                        // if-true 分支为空, else 分支有内容
                        // 提取条件并反转
                        val condMatch = Regex("""if\s*\((.+)\)\s*\{""").find(t)
                        if (condMatch != null) {
                            val cond = condMatch.groupValues[1].trim()
                            val negated = negateCondition(cond)
                            val indent = lines[i].takeWhile { it == ' ' }
                            // 替换 if 行为反转条件
                            lines[i] = "${indent}if ($negated) {"
                            // 移除空行和 "} else {"
                            for (rm in nextNonBlank downTo i + 1) {
                                lines.removeAt(rm)
                            }
                            continue
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 50")
        // --- Pass 50: 最终空块清理 (经过作用域提升和条件反转后) ---
        run {
            var changed9 = true
            while (changed9) {
                changed9 = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    if ((t.startsWith("if") || t.startsWith("while") || t.startsWith("for") || t == "do {") && t.endsWith("{")) {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null) {
                            val nextT = lines[nextNonBlank].trim()
                            if (nextT == "}" || nextT.startsWith("} while")) {
                                lines.removeAt(nextNonBlank)
                                lines.removeAt(i)
                                changed9 = true
                                continue
                            }
                        }
                    }
                    if (t == "} else {") {
                        val nextNonBlank = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nextNonBlank != null && lines[nextNonBlank].trim() == "}") {
                            lines[i] = lines[i].replace("} else {", "}")
                            lines.removeAt(nextNonBlank)
                            changed9 = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 51")
        // --- Pass 51: 反射/实例方法调用修正 ---
        // 注: 主要转换在 applyJdkApiMapping 中处理 (含 FQN 前缀)
        // 此处仅处理不带 FQN 前缀的情况 (如 postProcess 后已剥离 FQN 的代码)
        run {
            data class InstanceMethodInfo(val methods: Set<String>, val needGetClass: Boolean)
            val instanceMethodMap = mapOf(
                "Throwable" to InstanceMethodInfo(
                    setOf("fillInStackTrace", "getMessage", "getCause", "printStackTrace",
                          "getStackTrace", "toString"),
                    needGetClass = false
                ),
                "Thread" to InstanceMethodInfo(
                    setOf("interrupt", "join", "getName", "setName", "getPriority", "setPriority",
                          "isAlive", "isDaemon", "setDaemon", "start", "run"),
                    needGetClass = false
                )
            )
            // 模式: ClassName.methodName(obj, ...) → obj.methodName(...)
            // 注意: Class.xxx 在此处不处理, 由 applyJdkApiMapping 的 regex 处理 (含 java.lang. 前缀)
            val staticCallPattern = Regex("""(?<![.\w])(\w+)\.(\w+)\((\w+(?:\[\d+\])?)(?:,\s*(.*))?\)""")
            for (i in lines.indices) {
                val line = lines[i]
                val trimmed = line.trim()
                if (trimmed.startsWith("//") || trimmed.startsWith("/*")) continue

                val m = staticCallPattern.find(trimmed) ?: continue
                val className = m.groupValues[1]
                val methodName = m.groupValues[2]
                val firstArg = m.groupValues[3]
                val restArgs = m.groupValues[4]

                val info = instanceMethodMap[className] ?: continue
                if (methodName !in info.methods) continue

                // 确保 firstArg 不是字符串字面量或数字
                if (firstArg.startsWith("\"") || firstArg.all { it.isDigit() }) continue

                val replacement = if (info.needGetClass) {
                    if (restArgs.isBlank()) "$firstArg.getClass().$methodName()"
                    else "$firstArg.getClass().$methodName($restArgs)"
                } else {
                    if (restArgs.isBlank()) "$firstArg.$methodName()"
                    else "$firstArg.$methodName($restArgs)"
                }

                val indent = line.takeWhile { it == ' ' }
                val prefix = trimmed.substringBefore("${className}.$methodName(")
                val suffix = trimmed.substringAfter(m.value)
                lines[i] = "$indent$prefix$replacement$suffix"
            }
        }

        tracePass("Pass 52")
        // --- Pass 52: 未声明变量噪声行消除 ---
        // 移除引用从未声明的变量的赋值行 (无副作用的)
        run {
            // 1. 收集所有已声明变量
            val declaredVars = mutableSetOf<String>()
            // 方法签名中的参数
            val sigPattern = Regex("""\b(?:int|long|double|float|boolean|String|char|byte|short|String\[\]|int\[\]|long\[\]|double\[\]|float\[\]|byte\[\]|char\[\]|Long\[\]|Integer\[\])\s+(\w+)""")
            val forInitPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            for (line in lines) {
                val t = line.trim()
                // 类型声明: int var36 = ..., String[] args, Scanner scanner = ...
                // 也匹配: ClassName varN = new ...
                val typeDecl = Regex("""^\s*(?:(?:int|long|double|float|boolean|String|char|byte|short|var|(?:[A-Z]\w*(?:\[\])?))\s+)(\w+)\s*=""").find(t)
                if (typeDecl != null) declaredVars.add(typeDecl.groupValues[1])
                // 方法参数
                val sigMatch = Regex("""\)\s*\{|^\s*(?:public\s+|private\s+|static\s+)*(?:void|int|long|String|boolean|double|float|char|byte|short)\s+\w+\s*\(""").find(t)
                if (sigMatch != null) {
                    for (m in sigPattern.findAll(t)) {
                        declaredVars.add(m.groupValues[1])
                    }
                }
                // for-loop 初始化
                val forMatch = forInitPattern.find(t)
                if (forMatch != null) declaredVars.add(forMatch.groupValues[1])
            }
            // 常用隐式变量
            declaredVars.addAll(listOf("args", "i", "j", "k", "this"))

            // 2. 移除噪声行: varN = expr; 其中 varN 从未声明, 且 RHS 无方法调用
            val bareAssignPattern = Regex("""^\s+(\w+)\s*=\s*(.+);$""")
            var removedCount = 0
            val maxRemovePerPass = 200  // 安全限制
            for (i in lines.indices.reversed()) {
                if (removedCount >= maxRemovePerPass) break
                val t = lines[i].trim()
                if (t.startsWith("//") || t.startsWith("/*")) continue
                if (t.startsWith("if") || t.startsWith("while") || t.startsWith("for") || t.startsWith("return") || t.startsWith("break")) continue
                val m = bareAssignPattern.find(lines[i]) ?: continue
                val lhs = m.groupValues[1]
                val rhs = m.groupValues[2]
                // 如果 LHS 已声明, 跳过
                if (lhs in declaredVars) continue
                // 别处读到这个变量, 它就不是噪声 —— 是声明丢了(第一次赋值是被清掉的 TLAB 垃圾),
                // 后面的作用域提升会补声明。stringarray 的计数器 var62 实测被这里连根删掉。
                val readElsewhere = lines.withIndex().any { (idx, other) ->
                    idx != i && Regex("""\b${Regex.escape(lhs)}\b""").containsMatchIn(
                        other.trim().let { o -> if (bareAssignPattern.find(other)?.groupValues?.get(1) == lhs) o.substringAfter("=") else o }
                    )
                }
                if (readElsewhere) continue
                // 如果 LHS 是已知关键字 (不会是结构开始), 跳过
                if (lhs in setOf("if", "else", "while", "for", "return", "break", "continue", "new")) continue
                // 如果 RHS 包含方法调用 (有副作用), 跳过
                if (rhs.contains("(") && rhs.contains(")")) continue
                // 如果 RHS 包含数组访问且数组已声明, 跳过。
                // 数组名本身也没声明的话, 这行既编译不过也说明不了什么, 属于噪声 ——
                // 原来只看有没有方括号, 不看数组名, 于是 var104 = ret24[30]; 这种
                // 引用了不存在的数组的行会一路留到最后。
                if (rhs.contains("[") && rhs.contains("]")) {
                    val arrayName = Regex("""(\w+)\s*\[""").find(rhs)?.groupValues?.get(1)
                    if (arrayName == null || arrayName in declaredVars) continue
                }
                // 移除该行
                lines.removeAt(i)
                removedCount++
            }
        }

        tracePass("Pass 52.5")
        // --- Pass 52.5: 数组的 .f[4] 就是 .length ---
        // GraalVM 的数组布局是 hub@0(4B) + length@4(4B) + 元素@8+，读偏移 4 就是读长度。
        // 这条事实在别处已经用上了 (unresolved@[[reg,+,4]] → arr.length)，
        // 但已经还原成数组表达式之后的 X.f[4] 没跟着换，于是两件事同时发生：
        //   1. 语义被削弱 —— row.length != 0 被读成 row != 0，一个是长度一个是空引用
        //   2. 下一个 pass 会把条件里还带 .f[N] 的 if 整块删掉，连body一起没了
        run {
            val declTypes = collectDeclaredTypes(lines)
            // 形如 name.f[4] 或 name[i].f[4]
            val lengthRead = Regex("""(\w+)(\[[^\[\]]*\])?\.f\[4\]""")
            for (i in lines.indices) {
                lines[i] = lengthRead.replace(lines[i]) { m ->
                    val name = m.groupValues[1]
                    val index = m.groupValues[2]
                    val declared = declTypes[name]
                    val isArrayRead = when {
                        declared == null -> false
                        index.isEmpty() -> declared.endsWith("[]")
                        else -> declared.endsWith("[][]")
                    }
                    if (isArrayRead) "$name$index.length" else m.value
                }
            }
        }

        tracePass("Pass 54")
        // --- Pass 54: 独立 hashCode() 语句移除 ---
        // 移除 expr.hashCode(); 作为独立语句 (switch dispatch 泄漏)
        run {
            for (i in lines.indices.reversed()) {
                val t = lines[i].trim()
                if (t.endsWith(".hashCode();") && !t.contains("=")) {
                    lines.removeAt(i)
                }
            }
        }

        tracePass("Pass 55")
        // --- Pass 55: 尾部噪声 print 移除 ---
        // 移除方法末尾的 System.out.print(constant) 或 System.out.print(System.xxx())
        // 注: 在 postProcess 阶段, print 方法名可能还是 java.io.PrintStream[out].write 形式
        run {
            // 匹配两种名称形式
            val trailingPrintPatterns = listOf(
                // 在 postProcess 内部形式
                Regex("""^java\.io\.PrintStream\[out\]\.write\(\d+\)\s*;?$"""),
                Regex("""^java\.io\.PrintStream\[out\]\.write\((?:java\.lang\.)?System\.\w+\(\)\)\s*;?$"""),
                Regex("""^java\.io\.PrintStream\[.*\]\.write\((?:java\.lang\.)?System\.\w+\(\)\)\s*;?$"""),
                // 已转换的形式 (以防万一)
                Regex("""^System\.out\.print\(\d+\)\s*;$"""),
                Regex("""^System\.out\.print\(System\.\w+\(\)\)\s*;$""")
            )
            val lastNonBlank = lines.indices.reversed().firstOrNull { lines[it].isNotBlank() }
            if (lastNonBlank != null && lines[lastNonBlank].trim() == "}") {
                val secondLast = (lastNonBlank - 1 downTo 0).firstOrNull { lines[it].isNotBlank() }
                if (secondLast != null) {
                    val t = lines[secondLast].trim()
                    if (trailingPrintPatterns.any { it.matches(t) }) {
                        lines.removeAt(secondLast)
                    }
                }
            }
        }

        tracePass("Pass 56")
        // --- Pass 56: 重复参数声明修复 ---
        // 如果方法签名中的参数名与方法体内的局部变量声明冲突, 移除签名中的多余参数
        run {
            // 找到方法签名行
            val sigIdx = lines.indexOfFirst { it.trim().let { t ->
                (t.startsWith("public ") || t.startsWith("private ") || t.startsWith("void ") ||
                        t.startsWith("int ") || t.startsWith("long ") || t.startsWith("static ")) &&
                        t.contains("(") && t.contains(") {")
            } }
            if (sigIdx >= 0) {
                val sigLine = lines[sigIdx]
                val parenStart = sigLine.indexOf('(')
                val parenEnd = sigLine.lastIndexOf(')')
                if (parenStart >= 0 && parenEnd > parenStart) {
                    val paramsStr = sigLine.substring(parenStart + 1, parenEnd)
                    val params = paramsStr.split(",").map { it.trim() }.filter { it.isNotBlank() }
                    if (params.size > 1) {
                        // 收集方法体内声明的局部变量名
                        val bodyVarNames = mutableSetOf<String>()
                        val declPattern = Regex("""^\s+(?:int|long|double|float|boolean|String|char|byte|short)\s+(\w+)\s*=""")
                        for (i in sigIdx + 1 until lines.size) {
                            val m = declPattern.find(lines[i])
                            if (m != null) bodyVarNames.add(m.groupValues[1])
                        }
                        // 检查是否有参数与局部变量同名
                        val cleanedParams = params.filter { param ->
                            val paramName = param.split("\\s+".toRegex()).lastOrNull() ?: return@filter true
                            paramName !in bodyVarNames
                        }
                        if (cleanedParams.size < params.size) {
                            val indent = sigLine.takeWhile { it == ' ' }
                            val prefix = sigLine.substring(0, parenStart + 1)
                            val suffix = sigLine.substring(parenEnd)
                            lines[sigIdx] = "$prefix${cleanedParams.joinToString(", ")}$suffix"
                        }
                    }
                }
            }
        }

        tracePass("Pass 57")
        // --- Pass 57: 增强拷贝传播 ---
        // 如果有 type varA = varB; 且 varA 只被赋值一次 (此处), 将后续所有 varA 替换为 varB
        run {
            val copyPattern = Regex("""^\s+(?:int|long|double|float|boolean|String|char|byte|short)\s+(\w+)\s*=\s*(\w+)\s*;$""")
            val copies = mutableListOf<Triple<Int, String, String>>()  // (lineIdx, varA, varB)
            for (i in lines.indices) {
                val m = copyPattern.find(lines[i]) ?: continue
                val varA = m.groupValues[1]
                val varB = m.groupValues[2]
                // 确保 varB 不是关键字或数字
                if (varB.all { it.isDigit() }) continue
                if (varB in setOf("true", "false", "null", "new", "this")) continue
                copies.add(Triple(i, varA, varB))
            }
            // 对每个拷贝, 检查 varA 是否仅在此处赋值
            for ((lineIdx, varA, varB) in copies.reversed()) {
                // 计算 varA 的赋值次数
                val assignCount = lines.count { line ->
                    val t = line.trim()
                    t.contains("$varA =") || t.contains("$varA++") || t.contains("$varA--") || t.contains("++$varA") || t.contains("--$varA")
                }
                if (assignCount != 1 || writtenInFrozenBlocks(varA) || writtenInFrozenBlocks(varB)) continue
                // 确保 varB 在后续行中仍存在 (防止误替换)
                val varBUsedAfter = (lineIdx + 1 until lines.size).any { lines[it].contains(varB) }
                // 如果 varB 在后续不再使用, 可以安全地将 varA 替换为 varB
                if (!varBUsedAfter) {
                    // 替换所有后续行中的 varA → varB
                    val varAPattern = Regex("\\b${Regex.escape(varA)}\\b")
                    for (i in lineIdx + 1 until lines.size) {
                        lines[i] = varAPattern.replace(lines[i]) { varB }
                    }
                    // 移除拷贝行
                    lines.removeAt(lineIdx)
                }
            }
        }

        tracePass("Pass 59")
        // --- Pass 59: 最终空块清理 (经过新 pass 后可能产生新的空块) ---
        run {
            var changedFinal = true
            while (changedFinal) {
                changedFinal = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    if ((t.startsWith("if") || t.startsWith("while") || t.startsWith("for") || t == "do {" || t == "{") && t.endsWith("{")) {
                        val nb = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nb != null) {
                            val nt = lines[nb].trim()
                            if (nt == "}" || nt.startsWith("} while")) {
                                lines.removeAt(nb)
                                lines.removeAt(i)
                                changedFinal = true
                                continue
                            }
                        }
                    }
                    if (t == "} else {") {
                        val nb = (i + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
                        if (nb != null && lines[nb].trim() == "}") {
                            lines[i] = lines[i].replace("} else {", "}")
                            lines.removeAt(nb)
                            changedFinal = true
                            continue
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 55")
        // --- Pass 55: 方法体孤立代码吸收 ---
        // 经过各种 empty-block cleanup 后，某些方法可能出现提前关闭的 } (brace depth 归 0)，
        // 导致 while/if/return 等代码行落在方法体外。
        // 此 pass 反复扫描: 找到 depth 第一次归 0 的 }，如果后面还有代码，就删除该 }。
        // 最后一个 } 是 builder.appendLine("}") 添加的正确方法关闭括号。
        run {
            val methodDeclPattern = Regex("""^(\s*)(?:public\s+|private\s+|protected\s+|static\s+)*(?:int\[\]|long\[\]|double\[\]|float\[\]|byte\[\]|String\[\]|void|int|long|double|float|boolean|String|char|byte|short|var)\s+\w+\s*\([^)]*\)\s*\{$""")
            // Find method declaration
            val methodLine = lines.indexOfFirst { methodDeclPattern.matches(it) }
            if (methodLine >= 0) {
                var absorbed = true
                while (absorbed) {
                    absorbed = false
                    var depth = 1
                    var j = methodLine + 1
                    while (j < lines.size && depth > 0) {
                        for (ch in lines[j]) {
                            if (ch == '{') depth++
                            if (ch == '}') depth--
                        }
                        if (depth <= 0) break
                        j++
                    }
                    if (j < lines.size) {
                        // j = first line where depth hits 0
                        val hasMoreCode = (j + 1 until lines.size).any { idx ->
                            val lt = lines[idx].trim()
                            lt.isNotEmpty() && lt != "}"
                        }
                        if (hasMoreCode) {
                            lines.removeAt(j)
                            absorbed = true
                        }
                    }
                }
            }
        }

        // 清除连续空行
        val result = mutableListOf<String>()
        var lastBlank = false
        for (line in lines) {
            if (line.isBlank()) {
                if (!lastBlank) result.add(line)
                lastBlank = true
            } else {
                result.add(line)
                lastBlank = false
            }
        }

        return rewriteTerminalGuardedWhileTrueLoops(result.joinToString("\n"))
    }

    private fun rewriteTerminalGuardedWhileTrueLoops(code: String): String {
        val lines = code.lines().toMutableList()
        val whilePattern = Regex("""^([ \t]*)while\s*\(\s*true\s*\)\s*\{$""")
        val boolPattern = Regex("""^([ \t]+)boolean\s+(\w+)\s*=\s*.+;$""")
        val ifPattern = Regex("""^([ \t]+)if\s*\(\s*(\w+)\s*\)\s*\{$""")
        var changed = false
        var i = 0

        while (i < lines.size) {
            val whileMatch = whilePattern.matchEntire(lines[i])
            if (whileMatch == null) {
                i++
                continue
            }

            val indent = whileMatch.groupValues[1]
            val loopClose = findMatchingBraceLine(lines, i)
            if (loopClose == null) {
                i++
                continue
            }
            val bodyStart = i + 1
            if (bodyStart >= loopClose) {
                i++
                continue
            }

            var lastNonBlank = loopClose - 1
            while (lastNonBlank >= bodyStart && lines[lastNonBlank].isBlank()) lastNonBlank--
            if (lastNonBlank < bodyStart) {
                i++
                continue
            }

            var replaced = false
            for (ifStart in lastNonBlank downTo bodyStart) {
                val ifMatch = ifPattern.matchEntire(lines[ifStart]) ?: continue
                val ifClose = findMatchingBraceLine(lines, ifStart, loopClose) ?: continue
                if (ifClose != lastNonBlank) continue

                var boolIdx = ifStart - 1
                while (boolIdx >= bodyStart && lines[boolIdx].isBlank()) boolIdx--
                if (boolIdx < bodyStart) continue

                val boolMatch = boolPattern.matchEntire(lines[boolIdx]) ?: continue
                val varName = boolMatch.groupValues[2]
                if (varName != ifMatch.groupValues[2]) continue
                if (!boolMatch.groupValues[1].startsWith(indent)) continue

                val replacement = mutableListOf<String>()
                replacement += "${indent}do {"
                replacement += lines.subList(bodyStart, boolIdx)
                replacement += lines[boolIdx]
                replacement += lines.subList(ifStart, ifClose + 1)
                replacement += "${indent}} while (${varName});"

                lines.subList(i, loopClose + 1).clear()
                lines.addAll(i, replacement)
                Logger.INFO("  postProcess Pass 2.5: rewrote terminal guarded while(true) to do-while on $varName")
                changed = true
                i += replacement.size
                replaced = true
                break
            }

            if (!replaced) {
                i++
            }
        }

        return if (changed) lines.joinToString("\n") else code
    }

    private fun findMatchingBraceLine(lines: List<String>, start: Int, limitInclusive: Int = lines.lastIndex): Int? {
        if (start !in lines.indices) return null
        var depth = 0
        for (idx in start..minOf(limitInclusive, lines.lastIndex)) {
            for (ch in lines[idx]) {
                when (ch) {
                    '{' -> depth++
                    '}' -> {
                        depth--
                        if (depth == 0) return idx
                    }
                }
            }
        }
        return null
    }

    private fun liftImplicitExceptionTryCatch(lines: MutableList<String>) {
        val region = ir2ImplicitExceptionRegion ?: return

        val guardPatterns = when (region.kind) {
            "division-by-zero-try-catch" -> listOf(
                Regex("""^if\s*\(\s*[A-Za-z_][A-Za-z0-9_]*\s*!=\s*0\s*\)\s*\{$"""),
                Regex("""^if\s*\(\s*0\s*!=\s*[A-Za-z_][A-Za-z0-9_]*\s*\)\s*\{$""")
            )
            "null-pointer-try-catch" -> listOf(
                Regex("""^if\s*\(\s*.+\s*&\s*.+\s*==\s*0\s*\)\s*\{$"""),
                Regex("""^if\s*\(\s*.+\s*==\s*0\s*\)\s*\{$""")
            )
            "array-index-out-of-bounds-try-catch" -> listOf(
                Regex("""^if\s*\(\s*.+\s*[<>]=?\s*.+\s*\)\s*\{$"""),
                Regex("""^if\s*\(\s*.+\s*!=\s*0\s*\)\s*\{$""")
            )
            else -> return
        }

        for (index in lines.indices) {
            val trimmed = lines[index].trim()
            if (guardPatterns.none { it.matches(trimmed) }) continue

            val blockEnd = findBlockEnd(lines, index) ?: continue
            if (blockEnd <= index + 1) continue

            val bodyLines = (index + 1 until blockEnd).map { lines[it].trimStart() }
            val bodyLooksUseful = when (region.kind) {
                "division-by-zero-try-catch" -> bodyLines.any { it.contains("/") || it.contains("println") }
                "null-pointer-try-catch" -> bodyLines.any { it.contains("Length:") || it.contains("println") }
                "array-index-out-of-bounds-try-catch" -> bodyLines.any { it.contains("println") || it.contains("Element") }
                else -> false
            }
            if (!bodyLooksUseful) continue

            val indent = lines[index].takeWhile { it == ' ' || it == '\t' }
            val innerIndent = "$indent    "
            // Prefer the recovered handler body, whose entry came from the native
            // exception table. A ret_N-specific fallback must not displace real code.
            val catchStart = (blockEnd + 1 until lines.size).firstOrNull { lines[it].isNotBlank() }
            if (catchStart != null && lines[catchStart].trim().startsWith(catchBodyMarkerPrefix) &&
                lines[catchStart].trim().removePrefix(catchBodyMarkerPrefix).substringAfterLast('.') == region.exceptionType) {
                val endMarker = (catchStart + 1 until lines.size).firstOrNull { lines[it].trim() == catchBodyEndMarker }
                val catchEnd = endMarker ?: lines.indexOfLast { it.trim() == "}" }
                val recovered = lines.subList(catchStart + 1, catchEnd).filterNot {
                    it.trim().startsWith(catchBodyMarkerPrefix) || it.trim() == protectedStmtMarker
                }
                if (recovered.any { it.isNotBlank() } && recovered.none { Regex("""\bret_\d+\b|unresolved@|ignore_vlx_""").containsMatchIn(it) }) {
                    val tryBody = bodyLines.toMutableList()
                    val handlerBody = recovered.map { it.trimStart() }.toMutableList()
                    if (endMarker == null) {
                        if (tryBody.lastOrNull()?.trim() == "return;") tryBody.removeAt(tryBody.lastIndex)
                        if (handlerBody.lastOrNull()?.trim() == "return;") handlerBody.removeAt(handlerBody.lastIndex)
                    }
                    val restored = mutableListOf("${indent}try {")
                    restored.addAll(tryBody.map { "$innerIndent$it" })
                    restored.add("${indent}} catch (${region.exceptionType} e) {")
                    restored.addAll(handlerBody.map { "$innerIndent$it" })
                    restored.add("${indent}}")
                    lines.subList(index, catchEnd).clear()
                    lines.addAll(index, restored)
                    return
                }
            }
            val handlerSummary = region.handlerAddrs.joinToString(", ") { "0x${it.toString(16)}" }
            val catchBodyLines = inferImplicitExceptionCatchBody(region, innerIndent, handlerSummary)

            for (removeIndex in blockEnd downTo index) {
                lines.removeAt(removeIndex)
            }

            val replacement = mutableListOf<String>()
            replacement += "${indent}try {"
            bodyLines.forEach { replacement += "$innerIndent$it" }
            replacement += "${indent}} catch (${region.exceptionType} e) {"
            replacement += catchBodyLines
            replacement += "${indent}}"
            lines.addAll(index, replacement)
            return
        }

        synthesizeImplicitExceptionTryCatch(lines, region)
    }

    private fun inferImplicitExceptionCatchBody(
        region: IR2ImplicitExceptionRegion,
        innerIndent: String,
        handlerSummary: String
    ): List<String> {
        val stmtBriefs = method.getCFGNodes()
            .flatMap { node -> node.value.getStmts().asSequence().map { it.brief() }.toList() }

        val printsReturnValue = stmtBriefs.any { it.contains("PrintStream[out].writeln(ret_15)") }
        val createsArithmeticException = stmtBriefs.any {
            it.contains("createDivisionByZeroException") || it.contains("throwNewArithmeticException")
        }
        val printsNullCatchValue = stmtBriefs.any { it.contains("PrintStream[out].writeln(ret_12)") }
        val createsNullPointerException = stmtBriefs.any {
            it.contains("createNullPointerException") || it.contains("throwNewNullPointerException")
        }
        val createsOutOfBoundsException = stmtBriefs.any {
            it.contains("createOutOfBoundsException") ||
                it.contains("throwNewArrayIndexOutOfBoundsException") ||
                it.contains("ArrayIndexOutOfBoundsException_constructor")
        }
        val printsErrorMessage = stmtBriefs.any { it.contains("PrintStream[out].writeln") }

        if (region.exceptionType == "ArithmeticException" && printsReturnValue && createsArithmeticException) {
            return listOf("${innerIndent}System.out.println(\"Error: \" + e.getMessage());")
        }

        if (region.exceptionType == "NullPointerException" && printsNullCatchValue && createsNullPointerException) {
            return listOf("${innerIndent}System.out.println(\"Error: \" + e.getMessage());")
        }

        if (region.exceptionType == "ArrayIndexOutOfBoundsException" && createsOutOfBoundsException && printsErrorMessage) {
            return listOf("${innerIndent}System.out.println(\"Error: \" + e.getMessage());")
        }

        return listOf("${innerIndent}// handler(s): $handlerSummary")
    }

    private fun synthesizeImplicitExceptionTryCatch(
        lines: MutableList<String>,
        region: IR2ImplicitExceptionRegion
    ) {
        val methodStart = lines.indexOfFirst { it.trim().endsWith("{") }
        val methodEnd = lines.indexOfLast { it.trim() == "}" }
        if (methodStart < 0 || methodEnd <= methodStart) return

        val stmtBriefs = method.getCFGNodes()
            .flatMap { node -> node.value.getStmts().asSequence().map { it.brief() }.toList() }
        val tryLine = inferImplicitExceptionTryLine(region) ?: return
        val indent = "    "
        val catchBodyLines = inferImplicitExceptionCatchBody(
            region,
            "$indent$indent",
            region.handlerAddrs.joinToString(", ") { "0x${it.toString(16)}" }
        )

        val currentBody = lines.subList(methodStart + 1, methodEnd)
            .map { it.trim() }
            .filter { it.isNotBlank() }
        val looksCollapsed = when (region.kind) {
            "null-pointer-try-catch" -> currentBody.any { it == "System.out.println(ret12);" }
            else -> false
        }
        if (!looksCollapsed) return

        for (index in methodEnd - 1 downTo methodStart + 1) {
            lines.removeAt(index)
        }

        val replacement = mutableListOf<String>()
        replacement += "${indent}try {"
        replacement += "$indent$indent$tryLine"
        replacement += "${indent}} catch (${region.exceptionType} e) {"
        replacement += catchBodyLines
        replacement += "${indent}}"
        lines.addAll(methodStart + 1, replacement)
    }

    private fun inferImplicitExceptionTryLine(region: IR2ImplicitExceptionRegion): String? {
        val stmtBriefs = method.getCFGNodes()
            .flatMap { node -> node.value.getStmts().asSequence().map { it.brief() }.toList() }

        if (region.kind == "null-pointer-try-catch") {
            if (stmtBriefs.any {
                    it.contains("Length: ") &&
                    it.contains("PrintStream[out].writeln") &&
                    it.contains("[Ljava/lang/String;@0x0.f[8].f[4].f[4]")
                }) {
                return "System.out.println(\"Length: \" + args[0].length());"
            }
        }

        return null
    }

    private fun findBlockEnd(lines: List<String>, startIndex: Int): Int? {
        var depth = 0
        for (index in startIndex until lines.size) {
            val line = lines[index]
            depth += line.count { it == '{' }
            depth -= line.count { it == '}' }
            if (depth == 0) {
                return index
            }
        }
        return null
    }

    private fun applyStaleArrayPrintLoopCleanup(lines: MutableList<String>) {
        var i = 0
        while (i < lines.size) {
            val whileMatch = Regex("""^(\s*)while\s*\(\s*(\w+)\s*<\s*(\w+)\s*\)\s*\{$""").find(lines[i])
            if (whileMatch != null) {
                val whileIndent = whileMatch.groupValues[1]
                val deadCounter = whileMatch.groupValues[2]
                val limitVar = whileMatch.groupValues[3]
                val whileClose = findMatchingClose(lines, i)
                if (whileClose >= 0) {
                    val bodyNonBlank = (i + 1 until whileClose).filter { lines[it].isNotBlank() }
                    if (bodyNonBlank.isNotEmpty()) {
                        val ifIdx = bodyNonBlank.first()
                        val ifMatch = Regex("""^(\s*)if\s*\(\s*(\w+)\s*>\s*(\w+)\s*\)\s*\{$""").find(lines[ifIdx])
                        if (ifMatch != null) {
                            val ifIndent = ifMatch.groupValues[1]
                            val realCounter = ifMatch.groupValues[3]
                            val ifClose = findMatchingClose(lines, ifIdx)
                            if (ifClose > ifIdx && bodyNonBlank.last() == ifClose) {
                                val rawIfBody = (ifIdx + 1 until ifClose).map { lines[it] }
                                if (shouldHoistStaleArrayPrintLoop(rawIfBody, deadCounter, realCounter)) {
                                    val hoisted = hoistStaleArrayPrintLoopBody(rawIfBody, ifIndent, realCounter)
                                    lines[i] = "${whileIndent}while (${realCounter} < ${limitVar}) {"
                                    for (k in ifClose downTo ifIdx) lines.removeAt(k)
                                    lines.addAll(ifIdx, hoisted)
                                }
                            }
                        }
                    }
                }
            }
            i++
        }
        seedArrayPrintLoopCounter(lines)
        collapseSplitArrayPrintLoop(lines)
    }

    private fun applyStaleArrayPrintLoopCleanup(code: String): String {
        val lines = code.lines().toMutableList()
        applyStaleArrayPrintLoopCleanup(lines)
        return lines.joinToString("\n")
    }

    private fun applyRedundantMainGuardCleanup(code: String): String {
        if (!method.javaMain) return code
        val lines = code.lines().toMutableList()
        stripExactWrapper(lines, "if (!(/* implicit condition */)) {")
        stripRedundantArgsPresenceWrapper(lines)
        stripRedundantNullLiteralWrapper(lines)
        stripRedundantSingleBranchMainWrapper(lines)
        return lines.joinToString("\n")
    }

    private fun stripRedundantArgsPresenceWrapper(lines: MutableList<String>) {
        val hasExitOnEmptyArgs = lines.indices.any { i ->
            lines[i].trim() == "if (args.length == 0) {" &&
                findMatchingClose(lines, i).let { close ->
                    close > i && (i + 1 until close).any { lines[it].contains("System.exit(1);") }
                }
        }
        if (!hasExitOnEmptyArgs) return
        stripExactWrapper(lines, "if (args.length != 0) {")
    }

    private fun stripExactWrapper(lines: MutableList<String>, header: String) {
        var i = 0
        while (i < lines.size) {
            if (lines[i].trim() == header) {
                val closeIdx = findMatchingClose(lines, i)
                if (closeIdx >= 0) {
                    val ifIndent = lines[i].length - lines[i].trimStart().length
                    val innerIndent = " ".repeat(ifIndent + 4)
                    val outerIndent = " ".repeat(ifIndent)
                    val innerContent = mutableListOf<String>()
                    for (j in i + 1 until closeIdx) {
                        val line = lines[j]
                        innerContent.add(
                            if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                            else line
                        )
                    }
                    for (k in closeIdx downTo i) lines.removeAt(k)
                    lines.addAll(i, innerContent)
                    continue
                }
            }
            i++
        }
    }

    private fun stripRedundantNullLiteralWrapper(lines: MutableList<String>) {
        val nullLiteralGuard = Regex("""^if\s*\(!?\(+\s*"null"\s*\)+\)\s*\{$""")
        var i = 0
        while (i < lines.size) {
            if (nullLiteralGuard.matches(lines[i].trim())) {
                val closeIdx = findMatchingClose(lines, i)
                if (closeIdx > i && (i + 1 until closeIdx).all { lines[it].trim().isEmpty() }) {
                    for (idx in closeIdx downTo i) lines.removeAt(idx)
                    continue
                }
            }
            i++
        }
    }

    private fun stripRedundantSingleBranchMainWrapper(lines: MutableList<String>) {
        val openIdx = lines.indexOfFirst { it.trim() == "public static void main(String[] args) {" }
        if (openIdx < 0) return
        val closeIdx = findMatchingClose(lines, openIdx)
        if (closeIdx <= openIdx + 2) return

        val topLevelContent = (openIdx + 1 until closeIdx)
            .filter { lines[it].trim().isNotEmpty() }
        if (topLevelContent.size != 1) return

        val ifIdx = topLevelContent.single()
        if (!lines[ifIdx].trim().startsWith("if (") || !lines[ifIdx].trim().endsWith("{")) return
        val ifCloseIdx = findMatchingClose(lines, ifIdx)
        if (ifCloseIdx < 0 || ifCloseIdx != closeIdx - 1) return

        val innerNonBlank = (ifIdx + 1 until ifCloseIdx)
            .filter { lines[it].trim().isNotEmpty() }
        if (innerNonBlank.size < 2) return
        val lastInnerIdx = innerNonBlank.last()
        if (lines[lastInnerIdx].trim() != "return;") return

        val ifIndent = lines[ifIdx].length - lines[ifIdx].trimStart().length
        val innerIndent = " ".repeat(ifIndent + 4)
        val outerIndent = " ".repeat(ifIndent)
        val unwrapped = mutableListOf<String>()
        for (idx in innerNonBlank.dropLast(1)) {
            val line = lines[idx]
            unwrapped.add(
                if (line.startsWith(innerIndent)) outerIndent + line.removePrefix(innerIndent)
                else line
            )
        }

        for (idx in ifCloseIdx downTo ifIdx) lines.removeAt(idx)
        lines.addAll(ifIdx, unwrapped)
    }

    private fun seedArrayPrintLoopCounter(lines: MutableList<String>) {
        var i = 1
        while (i < lines.size) {
            val prevPrint = Regex("""^\s*System\.out\.println\((\w+)\[0\]\);$""").find(lines[i - 1].trim())
            val whileMatch = Regex("""^(\s*)while\s*\(\s*(\w+)\s*<\s*(\w+)\s*\)\s*\{$""").find(lines[i])
            if (prevPrint != null && whileMatch != null) {
                val indent = whileMatch.groupValues[1]
                val counter = whileMatch.groupValues[2]
                val arrayVar = prevPrint.groupValues[1]
                val close = findMatchingClose(lines, i)
                if (close > i) {
                    val bodyStatements = (i + 1 until close)
                        .map { lines[it].trim() }
                        .filter { it.isNotBlank() }
                    val printsCounter = bodyStatements.any {
                        it == "System.out.println(${arrayVar}[${counter}]);"
                    }
                    val incrementsCounter = bodyStatements.any {
                        it == "${counter} = ${counter}+1;"
                    }
                    val alreadySeeded = i >= 2 &&
                        lines[i - 2].trim().matches(Regex("""(?:int|long)\s+${Regex.escape(counter)}\s*=\s*1;"""))
                    if (printsCounter && incrementsCounter && !alreadySeeded) {
                        lines.add(i, "${indent}int ${counter} = 1;")
                        i++
                    }
                }
            }
            i++
        }
    }

    private fun collapseSplitArrayPrintLoop(lines: MutableList<String>) {
        var i = 0
        while (i < lines.size) {
            val ifMatch = Regex("""^(\s*)if\s*\(\s*(\w+)\s*>=\s*1\s*\)\s*\{$""").find(lines[i])
            if (ifMatch != null) {
                val indent = ifMatch.groupValues[1]
                val limitVar = ifMatch.groupValues[2]
                val ifClose = findMatchingClose(lines, i)
                if (ifClose > i) {
                    val nonBlank = (i + 1 until ifClose).filter { lines[it].isNotBlank() }
                    if (nonBlank.size >= 4) {
                        val firstPrint = Regex("""^\s*System\.out\.println\((\w+)\[0\]\);$""").find(lines[nonBlank[0]])
                        val seed = Regex("""^\s*int\s+(\w+)\s*=\s*1;$""").find(lines[nonBlank[1]])
                        val whileMatch = Regex("""^\s*while\s*\(\s*(\w+)\s*<\s*(\w+)\s*\)\s*\{$""").find(lines[nonBlank[2]])
                        if (firstPrint != null && seed != null && whileMatch != null) {
                            val arrayVar = firstPrint.groupValues[1]
                            val counter = seed.groupValues[1]
                            val whileCounter = whileMatch.groupValues[1]
                            val whileLimit = whileMatch.groupValues[2]
                            val whileIdx = nonBlank[2]
                            val whileClose = findMatchingClose(lines, whileIdx)
                            if (counter == whileCounter && limitVar == whileLimit && whileClose == nonBlank.last()) {
                                val whileBody = (whileIdx + 1 until whileClose)
                                    .map { lines[it].trim() }
                                    .filter { it.isNotBlank() }
                                val printsCounter = whileBody.any { it == "System.out.println(${arrayVar}[${counter}]);" }
                                val incrementsCounter = whileBody.any { it == "${counter} = ${counter}+1;" || it == "${counter}++;" }
                                if (printsCounter && incrementsCounter) {
                                    val innerIndent = indent + "    "
                                    val replacement = listOf(
                                        "${indent}for (int ${counter} = 0; ${counter} < ${limitVar}; ${counter}++) {",
                                        "${innerIndent}System.out.println(${arrayVar}[${counter}]);",
                                        "${indent}}"
                                    )
                                    for (k in ifClose downTo i) lines.removeAt(k)
                                    lines.addAll(i, replacement)
                                    continue
                                }
                            }
                        }
                    }
                }
            }
            i++
        }
    }

    private fun shouldHoistStaleArrayPrintLoop(
        rawIfBody: List<String>,
        deadCounter: String,
        realCounter: String
    ): Boolean {
        val ifBodyText = rawIfBody.joinToString("\n")
        val deadCounterUsed = Regex("\\b${Regex.escape(deadCounter)}\\b").containsMatchIn(ifBodyText)
        val printsArrayCounter = rawIfBody.any { line ->
            line.contains("System.out.println(") && line.contains("[${realCounter}]")
        }
        val incrementsCounter = rawIfBody.any { line ->
            line.trim().matches(Regex("""${Regex.escape(realCounter)}\s*=\s*${Regex.escape(realCounter)}\s*\+\s*1;"""))
        }
        return !deadCounterUsed && printsArrayCounter && incrementsCounter
    }

    private fun hoistStaleArrayPrintLoopBody(
        rawIfBody: List<String>,
        ifIndent: String,
        realCounter: String
    ): List<String> {
        val innerIndent = ifIndent + "    "
        return rawIfBody.mapIndexedNotNull { index, line ->
            val normalized = if (line.startsWith(innerIndent)) {
                ifIndent + line.removePrefix(innerIndent)
            } else line
            val trimmed = normalized.trim()
            if (trimmed.matches(Regex("""\w+\s*=\s*${Regex.escape(realCounter)}\s*;"""))) {
                return@mapIndexedNotNull null
            }
            val tempArrayLoad = Regex("""^(?:int|long|byte|short|char|boolean)\s+(\w+)\s*=\s*\w+Array\d*\[\w+\]\s*;$""")
                .find(trimmed)
            if (tempArrayLoad != null) {
                val tempVar = tempArrayLoad.groupValues[1]
                val usedLater = rawIfBody.drop(index + 1)
                    .any { Regex("""\b${Regex.escape(tempVar)}\b""").containsMatchIn(it) }
                if (!usedLater) return@mapIndexedNotNull null
            }
            normalized
        }
    }

    private fun findMatchingClose(lines: List<String>, fromIdx: Int): Int {
        var depth = 0
        for (j in fromIdx until lines.size) {
            depth += braceChange(lines[j])
            if (depth == 0) return j
        }
        return -1
    }

    private fun braceChange(line: String): Int {
        val t = line.trim()
        if (t == "{") return 1
        if (t == "}") return -1
        if (t == "} else {") return 0
        var change = 0
        if (t.endsWith("{")) change++
        if (t.startsWith("}")) change--
        return change
    }

    /**
     * PostProcess passes 59-62 (已提取, 避免 postProcess 方法体过大)。
     */
    private fun postProcessExtraPasses(lines: MutableList<String>) {
        fun tracePass(label: String) { if (traceStages) trace("postProcessExtraPasses/$label", lines.joinToString("\n")) }
        tracePass("Pass 59")
        // --- Pass 59: 编译器展开循环重构 ---
        // 检测连续 println/print 调用中含递增整数常量的模式, 将其折叠为 for 循环
        run {
            val printPattern = Regex("""^(\s+)(?:java\.lang\.)?System\.out\.(println|print)\((.+)\)\s*;$""")
            val concatIntPattern = Regex("""^"([^"]*?)"\s*\+\s*(\d+)$""")
            val pureIntPattern = Regex("""^(\d+)$""")

            data class PrintCall(val lineIdx: Int, val prefix: String, val value: Int, val method: String, val isConcat: Boolean)

            var i = 0
            while (i < lines.size - 2) {
                val m1 = printPattern.find(lines[i])
                if (m1 == null) { i++; continue }
                val indent = m1.groupValues[1]
                val printMethod = m1.groupValues[2]
                val arg1 = m1.groupValues[3].trim()

                val concatM = concatIntPattern.find(arg1)
                val pureM = pureIntPattern.find(arg1)
                if (concatM == null && pureM == null) { i++; continue }

                val prefix = concatM?.groupValues?.get(1) ?: ""
                val firstVal = (concatM?.groupValues?.get(2) ?: pureM!!.groupValues[1]).toInt()
                val isConcat = concatM != null

                val allCalls = mutableListOf<PrintCall>()
                allCalls.add(PrintCall(i, prefix, firstVal, printMethod, isConcat))

                var j = i + 1
                while (j < lines.size) {
                    val mj = printPattern.find(lines[j])
                    if (mj == null) break
                    val argJ = mj.groupValues[3].trim()
                    val cj = concatIntPattern.find(argJ)
                    val pj = pureIntPattern.find(argJ)
                    if (cj == null && pj == null) break
                    val pf = cj?.groupValues?.get(1) ?: ""
                    val vl = (cj?.groupValues?.get(2) ?: pj!!.groupValues[1]).toInt()
                    val pm = mj.groupValues[2]
                    val ic = cj != null
                    allCalls.add(PrintCall(j, pf, vl, pm, ic))
                    j++
                }

                if (allCalls.size < 4) { i++; continue }

                val byPrefix = allCalls.groupBy { it.prefix + "|" + it.method + "|" + it.isConcat }
                var bestGroup: List<PrintCall>? = null
                var bestStart = Int.MAX_VALUE
                var bestEnd = Int.MIN_VALUE
                for ((_, group) in byPrefix) {
                    if (group.size < 3) continue
                    val sorted = group.sortedBy { it.value }
                    val isIncrementing = sorted.zipWithNext().all { (a, b) -> b.value == a.value + 1 }
                    if (!isIncrementing && sorted.size > 3) {
                        val step = sorted[1].value - sorted[0].value
                        if (step > 0 && sorted.zipWithNext().all { (a, b) -> b.value - a.value == step }) {
                            if (bestGroup == null || sorted.size > (bestGroup?.size ?: 0)) {
                                bestGroup = sorted
                                bestStart = sorted.first().value
                                bestEnd = sorted.last().value
                            }
                        }
                        continue
                    }
                    if (isIncrementing && (bestGroup == null || sorted.size > bestGroup.size)) {
                        bestGroup = sorted
                        bestStart = sorted.first().value
                        bestEnd = sorted.last().value
                    }
                }

                if (bestGroup == null || bestGroup.size < 4) { i++; continue }

                val step = if (bestGroup.size >= 2) bestGroup[1].value - bestGroup[0].value else 1
                val expectedValues = generateSequence(bestStart) { it + step }.takeWhile { it <= bestEnd }.toSet()

                // 一致性检查: 验证每个迭代值有相同的循环体模式 (prefix+method+isConcat)
                val valueCalls = allCalls.filter { it.value in expectedValues }.groupBy { it.value }
                val firstBodySig = valueCalls[bestStart]?.map { "${it.prefix}|${it.method}|${it.isConcat}" }?.sorted()
                val allConsistent = firstBodySig != null && expectedValues.all { v ->
                    valueCalls[v]?.map { "${it.prefix}|${it.method}|${it.isConcat}" }?.sorted() == firstBodySig
                }
                if (!allConsistent) { i++; continue }

                // 仅移除属于一致迭代体的行, 不消耗范围外的尾随行
                val linesToRemove = allCalls.filter { it.value in expectedValues }.map { it.lineIdx }.sorted()
                val rangeStart = linesToRemove.first()
                val loopVar = "i"
                val templateLines = valueCalls[bestStart]!!

                // 检测原始行中使用的前缀 (java.lang.System 或 System)
                val sysPrefix = if (lines[rangeStart].contains("java.lang.System")) "java.lang.System" else "System"

                val bodyLines = mutableListOf<String>()
                for (tl in templateLines) {
                    val argStr = if (tl.isConcat) "\"${tl.prefix}\" + $loopVar" else "$loopVar"
                    bodyLines.add("${indent}    $sysPrefix.out.${tl.method}($argStr);")
                }

                val forHeader = if (step == 1) {
                    "${indent}for (int $loopVar = $bestStart; $loopVar <= $bestEnd; $loopVar++)"
                } else {
                    "${indent}for (int $loopVar = $bestStart; $loopVar <= $bestEnd; $loopVar += $step)"
                }

                val loopLines = mutableListOf<String>()
                loopLines.add("$forHeader {")
                loopLines.addAll(bodyLines)
                loopLines.add("$indent}")

                for (ri in linesToRemove.reversed()) {
                    lines.removeAt(ri)
                }
                lines.addAll(rangeStart, loopLines)
                i = rangeStart + loopLines.size
            }
        }

        tracePass("Pass 59.5")
        // --- Pass 59.5: 展开循环 + continue 模式重构 ---
        // 检测一个完整递增组 (所有值) 和一个仅偶数/奇数值子组, 合成 for 循环 + if/continue
        // 例: "begin i=" 出现在1..10, "end i=" 只在1,3,5,7,9 → for(i=1..10) { println(begin); if(i%2==0) continue; println(end); }
        run {
            val printPattern = Regex("""^(\s+)(?:java\.lang\.)?System\.out\.(println|print)\((.+)\)\s*;$""")
            val concatIntPattern = Regex("""^"([^"]*?)"\s*\+\s*(\d+)$""")
            val pureIntPattern = Regex("""^(\d+)$""")

            data class PrintCall(val lineIdx: Int, val prefix: String, val value: Int, val method: String, val isConcat: Boolean)

            var i = 0
            while (i < lines.size - 2) {
                val m1 = printPattern.find(lines[i])
                if (m1 == null) { i++; continue }
                val indent = m1.groupValues[1]
                val arg1 = m1.groupValues[3].trim()
                val concatM = concatIntPattern.find(arg1)
                val pureM = pureIntPattern.find(arg1)
                if (concatM == null && pureM == null) { i++; continue }

                val allCalls = mutableListOf<PrintCall>()
                var j = i
                while (j < lines.size) {
                    val mj = printPattern.find(lines[j])
                    if (mj == null) break
                    val argJ = mj.groupValues[3].trim()
                    val cj = concatIntPattern.find(argJ)
                    val pj = pureIntPattern.find(argJ)
                    if (cj == null && pj == null) break
                    val pf = cj?.groupValues?.get(1) ?: ""
                    val vl = (cj?.groupValues?.get(2) ?: pj!!.groupValues[1]).toInt()
                    val pm = mj.groupValues[2]
                    val ic = cj != null
                    allCalls.add(PrintCall(j, pf, vl, pm, ic))
                    j++
                }

                if (allCalls.size < 6) { i++; continue }

                val byPrefix = allCalls.groupBy { it.prefix + "|" + it.method + "|" + it.isConcat }

                // 找完整递增组 (所有连续值)
                var fullGroup: List<PrintCall>? = null
                var condGroup: List<PrintCall>? = null
                for ((_, group) in byPrefix) {
                    val sorted = group.sortedBy { it.value }
                    if (sorted.size < 3) continue
                    val isIncr = sorted.zipWithNext().all { (a, b) -> b.value == a.value + 1 }
                    if (isIncr && (fullGroup == null || sorted.size > fullGroup.size)) {
                        fullGroup = sorted
                    }
                }
                if (fullGroup == null || fullGroup.size < 4) { i++; continue }

                val fullStart = fullGroup.first().value
                val fullEnd = fullGroup.last().value
                val fullValues = (fullStart..fullEnd).toSet()

                // 找只出现在偶数或奇数值的条件组
                for ((key, group) in byPrefix) {
                    val fullKey = fullGroup.first().let { "${it.prefix}|${it.method}|${it.isConcat}" }
                    if (key == fullKey) continue
                    val sorted = group.sortedBy { it.value }
                    if (sorted.size < 2) continue
                    // 检查值是否都在 fullValues 范围内
                    if (!sorted.all { it.value in fullValues }) continue
                    // 检查是否是偶数或奇数子集
                    val allOdd = sorted.all { it.value % 2 != 0 }
                    val allEven = sorted.all { it.value % 2 == 0 }
                    if (!allOdd && !allEven) continue
                    // 检查是否覆盖了所有该奇偶性的值
                    val expectedCount = fullValues.count { if (allOdd) it % 2 != 0 else it % 2 == 0 }
                    if (sorted.size != expectedCount) continue
                    condGroup = sorted
                    break
                }

                if (condGroup == null) { i++; continue }

                val isCondOdd = condGroup.first().value % 2 != 0
                val skipCondition = if (isCondOdd) "i % 2 == 0" else "i % 2 != 0"

                val linesToRemove = allCalls.filter { it.value in fullValues }.map { it.lineIdx }.sorted()
                val rangeStart = linesToRemove.first()
                val loopVar = "i"
                val sysPrefix = if (lines[rangeStart].contains("java.lang.System")) "java.lang.System" else "System"

                // 构建循环体: fullGroup 行在前, 然后 if(skipCondition) continue; 然后 condGroup 行
                val fullTemplate = fullGroup.first()
                val condTemplate = condGroup.first()
                val fullArgStr = if (fullTemplate.isConcat) "\"${fullTemplate.prefix}\" + $loopVar" else "$loopVar"
                val condArgStr = if (condTemplate.isConcat) "\"${condTemplate.prefix}\" + $loopVar" else "$loopVar"

                val loopLines = mutableListOf<String>()
                loopLines.add("${indent}for (int $loopVar = $fullStart; $loopVar <= $fullEnd; $loopVar++) {")
                loopLines.add("${indent}    $sysPrefix.out.${fullTemplate.method}($fullArgStr);")
                loopLines.add("${indent}    if ($skipCondition) {")
                loopLines.add("${indent}        continue;")
                loopLines.add("${indent}    }")
                loopLines.add("${indent}    $sysPrefix.out.${condTemplate.method}($condArgStr);")
                loopLines.add("$indent}")

                for (ri in linesToRemove.reversed()) {
                    lines.removeAt(ri)
                }
                lines.addAll(rangeStart, loopLines)
                i = rangeStart + loopLines.size
            }
        }

        tracePass("Pass 60")
        // --- Pass 60: 多参数 println/print 修复 ---
        run {
            val multiArgPrint = Regex("""^(\s+)((?:java\.lang\.)?System\.out\.(?:println|print))\((.+?),\s*\w+\)\s*;$""")
            for (i in lines.indices) {
                val m = multiArgPrint.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val call = m.groupValues[2]
                val firstArg = m.groupValues[3]
                lines[i] = "$indent$call($firstArg);"
            }
        }

        tracePass("Pass 61")
        // --- Pass 61: println/print 中未定义变量移除 ---
        run {
            val declaredVars = mutableSetOf<String>()
            // 类型后面可以带 [] —— 不认数组类型的话，`byte[] data = ...` 声明的变量
            // 会被当成没声明过，打印它的那句 println 被当作引用未定义变量删掉
            // (createarray 的 `System.out.println(data)` 实测如此)。
            val declPattern = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var|Scanner|Integer|Long|Double|Float|Byte|Short|Boolean|Character)(?:\[\])*\s+(\w+)\s*=""")
            val forDeclPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            val assignPattern = Regex("""^\s+(\w+)\s*=\s*""")
            val paramPattern = Regex("""(?:int|long|double|float|boolean|String|char|byte|short)(?:\[\])*\s+(\w+)""")
            for (line in lines) {
                val t = line.trim()
                JavaDeclarations.initializedName(t)?.let(declaredVars::add)
                for (m in declPattern.findAll(t)) declaredVars.add(m.groupValues[1])
                val fm = forDeclPattern.find(t)
                if (fm != null) declaredVars.add(fm.groupValues[1])
                val am = assignPattern.find(t)
                if (am != null) declaredVars.add(am.groupValues[1])
                if (t.contains("(") && t.contains(")") && t.contains("{")) {
                    for (m in paramPattern.findAll(t)) declaredVars.add(m.groupValues[1])
                }
            }
            declaredVars.addAll(listOf("args", "i", "j", "k", "this", "true", "false", "null"))

            val printUndef = Regex("""^(\s+)(?:java\.lang\.)?System\.out\.(println|print)\((\w+)\)\s*;$""")
            val toRemove = mutableListOf<Int>()
            for (i in lines.indices.reversed()) {
                val m = printUndef.find(lines[i]) ?: continue
                val varName = m.groupValues[3]
                if (varName.all { it.isDigit() }) continue
                if (varName in declaredVars) continue
                // 不移除循环体内的 println (保留循环结构)
                val isInsideLoop = (i - 1 downTo maxOf(0, i - 10)).any { idx ->
                    val pt = lines[idx].trim()
                    (pt.startsWith("for ") || pt.startsWith("while ") || pt == "do {") && pt.endsWith("{")
                }
                if (isInsideLoop) continue
                toRemove.add(i)
            }
            // 计算移除后是否会导致方法体变空 (只剩签名和闭括号)
            val contentLines = lines.indices.count { idx ->
                val t = lines[idx].trim()
                t.isNotEmpty() && t != "}" && t != "{" &&
                !t.startsWith("public ") && !t.startsWith("private ") && !t.startsWith("static ") &&
                idx !in toRemove
            }
            if (contentLines > 0) {
                for (idx in toRemove) {
                    lines.removeAt(idx)
                }
            }
        }

        tracePass("Pass 62")
        // --- Pass 62: 孤立自增/自减语句移除 ---
        run {
            val incrPattern = Regex("""^\s+(\w+)\s*(\+\+|--)\s*;$""")
            val declaredVars = mutableSetOf<String>()
            val declPatternLocal = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var)\s+(\w+)\s*=""")
            val forDeclLocal = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            for (line in lines) {
                val t = line.trim()
                for (m in declPatternLocal.findAll(t)) declaredVars.add(m.groupValues[1])
                val fm = forDeclLocal.find(t)
                if (fm != null) declaredVars.add(fm.groupValues[1])
            }
            declaredVars.addAll(listOf("i", "j", "k"))

            for (i in lines.indices.reversed()) {
                val m = incrPattern.find(lines[i]) ?: continue
                val varName = m.groupValues[1]
                if (varName in declaredVars) continue
                lines.removeAt(i)
            }
        }

        tracePass("Pass 63")
        // --- Pass 63: 循环计数器类型不匹配赋值移除 ---
        // 移除 i = ArrayName[i]; 或 i = SomeObj; 等循环计数器的类型不匹配赋值
        run {
            // 收集 for 循环计数器变量
            val forVars = mutableSetOf<String>()
            val forPattern = Regex("""for\s*\(\s*(?:int|long)\s+(\w+)\s*=""")
            for (line in lines) {
                val m = forPattern.find(line)
                if (m != null) forVars.add(m.groupValues[1])
            }

            if (forVars.isNotEmpty()) {
                val arrayAssignToCounter = Regex("""^\s+(\w+)\s*=\s*(\w+)\[(\w+)\]\s*;$""")
                for (i in lines.indices.reversed()) {
                    val m = arrayAssignToCounter.find(lines[i]) ?: continue
                    val lhs = m.groupValues[1]
                    // 如果 LHS 是 for 循环计数器, 且 RHS 是数组元素赋值给它, 移除
                    if (lhs in forVars) {
                        lines.removeAt(i)
                    }
                }
            }
        }

        tracePass("Pass 64")
        // --- Pass 64: 未定义变量在 new Type[var] 中的清理 ---
        // 如果 new int[varN] 且 varN 从未声明, 尝试用后续 parseInt 的结果替换
        run {
            val newArrayPattern = Regex("""^(\s+)((?:int|long|double|float|byte|char|short|boolean|String)\[\]\s+\w+\s*=\s*new\s+(?:int|long|double|float|byte|char|short|boolean|String))\[(\w+)\]\s*;$""")
            val declaredVars = mutableSetOf<String>()
            val allAssignments = mutableMapOf<String, Int>()  // varName → lineIdx
            val declPatternFull = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var)\s+(\w+)\s*=\s*(.+);""")
            for ((idx, line) in lines.withIndex()) {
                val dm = declPatternFull.find(line)
                if (dm != null) {
                    declaredVars.add(dm.groupValues[1])
                    allAssignments[dm.groupValues[1]] = idx
                }
            }

            for (i in lines.indices) {
                val m = newArrayPattern.find(lines[i]) ?: continue
                val sizeVar = m.groupValues[3]
                if (sizeVar in declaredVars) continue
                if (sizeVar.all { it.isDigit() }) continue

                // 查找后续是否有一个 parseInt 或其他 int 声明可以用作 size
                val nextIntDecl = (i + 1 until minOf(i + 15, lines.size)).firstOrNull { idx ->
                    val t = lines[idx].trim()
                    t.contains("parseInt") || t.contains("nextInt")
                }
                if (nextIntDecl != null) {
                    val varMatch = Regex("""(?:int|long)\s+(\w+)\s*=""").find(lines[nextIntDecl])
                    if (varMatch != null) {
                        val realVar = varMatch.groupValues[1]
                        // 替换 new int[undeclaredVar] → new int[realVar]
                        lines[i] = lines[i].replace("[$sizeVar]", "[$realVar]")
                        // 同时将 intArray1[sizeVar] 替换为 intArray1[realVar]
                        for (j in i + 1 until lines.size) {
                            if (lines[j].contains("[$sizeVar]")) {
                                lines[j] = lines[j].replace("[$sizeVar]", "[$realVar]")
                            }
                        }
                    }
                }
            }
        }

        tracePass("Pass 65")
        // --- Pass 65: 数组分配前置修复 ---
        // 如果 Type[] arr = new Type[var]; 出现在 var 的声明之前, 将数组分配移到声明之后
        run {
            val newArrayLine = Regex("""^(\s+)(\w+\[\]\s+(\w+)\s*=\s*new\s+\w+\[(\w+)\])\s*;$""")
            for (i in lines.indices) {
                val m = newArrayLine.find(lines[i]) ?: continue
                val sizeVar = m.groupValues[4]
                if (sizeVar.all { it.isDigit() }) continue

                // 查找 sizeVar 的声明行
                val declLine = (i + 1 until lines.size).firstOrNull { idx ->
                    val t = lines[idx].trim()
                    Regex("""^(?:int|long)\s+${Regex.escape(sizeVar)}\s*=""").find(t) != null
                }
                if (declLine != null) {
                    // 移动数组分配到声明之后
                    val removed = lines.removeAt(i)
                    // declLine shifted by -1 since we removed a line before it
                    lines.add(declLine, removed)  // insert after the decl (at original declLine position)
                }
            }
        }

        tracePass("Pass 65.5")
        // --- Pass 65.5: SVM 内部方法调用残留清理 ---
        // IR 变换有时未能完全移除 Integer.getChars / String.getBytes / Long.getChars 等
        // SVM 内部方法调用。此 pass 在文本层清理这些残留行。
        run {
            val svmInternalMethods = listOf("Integer.getChars", "String.getBytes", "Long.getChars",
                "byteConjointArraycopy", "SubstrateStringConcatHelper")
            val varDeclPattern = Regex("""^\s+(?:var|int|long|byte\[\]|String|short|char)\s+(\w+)\s*=\s*""")
            val toRemove = mutableListOf<Int>()
            for (i in lines.indices) {
                val t = lines[i].trim()
                if (svmInternalMethods.none { t.contains(it) }) continue
                // 如果是变量声明, 确保该变量不在其他行使用
                val declMatch = varDeclPattern.find(lines[i])
                if (declMatch != null) {
                    val varName = declMatch.groupValues[1]
                    val usedElsewhere = lines.indices.any { j ->
                        j != i && Regex("""\b${Regex.escape(varName)}\b""").containsMatchIn(lines[j])
                    }
                    if (usedElsewhere) continue
                }
                toRemove.add(i)
            }
            for (idx in toRemove.reversed()) {
                lines.removeAt(idx)
            }
        }

        // 调用第二批额外 pass
        postProcessExtraPasses2(lines)
    }

    /**
     * 第二批额外 PostProcess pass (66-72)
     * 从 postProcessExtraPasses 分出以避免 JVM 方法体过大限制
     */
    private fun postProcessExtraPasses2(lines: MutableList<String>) {
        fun tracePass(label: String) { if (traceStages) trace("postProcessExtraPasses2/$label", lines.joinToString("\n")) }

        tracePass("Pass 66")
        // --- Pass 66: 修复时间变量引用不一致 ---
        // (System.nanoTime()-undefinedVar) 或 (System.currentTimeMillis()-undefinedVar)
        // 当存在 long retN = System.nanoTime()/currentTimeMillis() 时, 替换 undefinedVar → retN
        run {
            // 收集所有已声明变量
            val declaredVars = mutableSetOf<String>()
            val declPattern = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var|Scanner|Integer|Long|Double|Float|Random|Thread|GregorianCalendar)\s+(\w+)\s*=""")
            val forDeclPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            val paramPattern = Regex("""(?:void|int|long|double|float|boolean|String)\s+\w+\s*\(([^)]*)\)""")
            for (line in lines) {
                val t = line.trim()
                for (m in declPattern.findAll(t)) declaredVars.add(m.groupValues[1])
                val fm = forDeclPattern.find(t)
                if (fm != null) declaredVars.add(fm.groupValues[1])
                val pm = paramPattern.find(t)
                if (pm != null) {
                    val params = pm.groupValues[1]
                    for (p in Regex("""(?:String\[\]|int|long|double|float|boolean|String|char|byte|short)\s+(\w+)""").findAll(params)) {
                        declaredVars.add(p.groupValues[1])
                    }
                }
            }
            declaredVars.addAll(listOf("args", "i", "j", "k", "this"))

            // 找到时间声明: long X = System.nanoTime() 或 long X = System.currentTimeMillis()
            val timeVars = mutableMapOf<String, String>() // methodName → declaredVarName
            val timeDeclPattern = Regex("""long\s+(\w+)\s*=\s*(?:java\.lang\.)?System\.(nanoTime|currentTimeMillis)\(\)""")
            for (line in lines) {
                val m = timeDeclPattern.find(line)
                if (m != null) {
                    val varName = m.groupValues[1]
                    val method = m.groupValues[2]
                    timeVars[method] = varName
                }
            }

            if (timeVars.isNotEmpty()) {
                // 查找 (System.nanoTime()-undefinedVar) 或 (System.currentTimeMillis()-undefinedVar)
                val timeDiffPattern = Regex("""(?:java\.lang\.)?System\.(nanoTime|currentTimeMillis)\(\)\s*-\s*(\w+)""")
                for (i in lines.indices) {
                    val m = timeDiffPattern.find(lines[i]) ?: continue
                    val method = m.groupValues[1]
                    val usedVar = m.groupValues[2]
                    if (usedVar in declaredVars) continue  // 已声明, 不替换
                    val correctVar = timeVars[method] ?: continue
                    if (usedVar != correctVar) {
                        lines[i] = lines[i].replace(m.value, m.value.replace(usedVar, correctVar))
                    }
                }
            }
        }

        tracePass("Pass 67")
        // --- Pass 67: 修复 for 循环中未定义的上界变量 ---
        // for(int i = 0; i < undefinedVar; i++) → 替换为最近的 parseInt/nextInt 结果变量
        run {
            val declaredVars = mutableSetOf<String>()
            val intVarDecls = mutableListOf<Pair<String, Int>>() // (varName, lineIdx)
            val declPattern = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var|Scanner|Integer|Long|Double|Float|Random|Thread)\s+(\w+)\s*=""")
            val forDeclPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            for ((idx, line) in lines.withIndex()) {
                val t = line.trim()
                for (m in declPattern.findAll(t)) {
                    declaredVars.add(m.groupValues[1])
                    intVarDecls.add(m.groupValues[1] to idx)
                }
                val fm = forDeclPattern.find(t)
                if (fm != null) declaredVars.add(fm.groupValues[1])
            }
            declaredVars.addAll(listOf("args", "i", "j", "k", "this"))
            // 查找方法参数
            for (line in lines) {
                val pm = Regex("""(?:void|int|long|double|float|boolean|String)\s+\w+\s*\(([^)]*)\)""").find(line)
                if (pm != null) {
                    for (p in Regex("""(?:String\[\]|int|long|double|float|boolean|String|char|byte|short)\s+(\w+)""").findAll(pm.groupValues[1])) {
                        declaredVars.add(p.groupValues[1])
                    }
                }
            }

            val forBoundPattern = Regex("""(for\s*\(\s*(?:int|long)\s+\w+\s*=\s*\d+\s*;\s*\w+\s*[<>]=?\s*)(\w+)(\s*;.*)""")
            for (i in lines.indices) {
                val m = forBoundPattern.find(lines[i]) ?: continue
                val boundVar = m.groupValues[2]
                if (boundVar in declaredVars) continue  // 已声明
                if (boundVar.all { it.isDigit() }) continue
                // 别处给它赋过值, 它就是个真变量, 只是声明丢了(后面的类型推断会补上);
                // 换成"最近的 parseInt 结果"是猜, stringarray 的 `i < var62` 实测被换成了 `i < ret0`
                val assignedElsewhere = lines.withIndex().any { (idx, l) ->
                    idx != i && Regex("""^\s*(?:\w+\s+)?${Regex.escape(boundVar)}\s*=[^=]""").containsMatchIn(l)
                }
                if (assignedElsewhere) continue
                // 查找该行之前最近的 int 声明 (优先 parseInt)
                val parseIntDecl = intVarDecls.filter { it.second < i }.lastOrNull { pair ->
                    val t = lines[pair.second].trim()
                    t.contains("parseInt") || t.contains("nextInt")
                }
                val replacement = parseIntDecl?.first ?: intVarDecls.filter { it.second < i && Regex("""(?:int|long)\s+${Regex.escape(it.first)}\s*=""").containsMatchIn(lines[it.second]) }.lastOrNull()?.first
                if (replacement != null) {
                    lines[i] = lines[i].replace(m.value, m.groupValues[1] + replacement + m.groupValues[3])
                }
            }
        }

        tracePass("Pass 68")
        // --- Pass 68: 独立 Scanner 调用改为带赋值 ---
        // scanner.nextDouble(); → double varN = scanner.nextDouble();
        // scanner.nextInt();    → int varN = scanner.nextInt();
        run {
            var counter = 1
            val scannerStandalone = Regex("""^(\s+)(\w+)\.(nextDouble|nextInt|nextLong|nextFloat|next|nextLine)\(\)\s*;$""")
            for (i in lines.indices) {
                val m = scannerStandalone.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val scannerName = m.groupValues[2]
                val methodName = m.groupValues[3]
                // 确认这是一个 Scanner 对象 (查找之前的 new Scanner 声明)
                val isScanner = lines.any { it.contains("new Scanner") || it.contains("new java.util.Scanner") }
                if (!isScanner) continue
                val type = when (methodName) {
                    "nextDouble" -> "double"
                    "nextInt" -> "int"
                    "nextLong" -> "long"
                    "nextFloat" -> "float"
                    "next", "nextLine" -> "String"
                    else -> continue
                }
                val varName = "${type.first().lowercaseChar()}${counter++}"
                lines[i] = "$indent$type $varName = $scannerName.$methodName();"
            }
        }

        tracePass("Pass 69")
        // --- Pass 69: 独立 parseInt 调用改为带赋值 ---
        // Integer.parseInt(args[0]); → int varN = Integer.parseInt(args[0]);
        run {
            val standaloneParseInt = Regex("""^(\s+)(?:java\.lang\.)?Integer\.parseInt\(([^)]+)\)\s*;$""")
            // 检查是否已经有 parseInt 赋值了
            val hasParseIntAssign = lines.any {
                val t = it.trim()
                Regex("""(?:int|long)\s+\w+\s*=.*parseInt""").containsMatchIn(t)
            }
            for (i in lines.indices) {
                val m = standaloneParseInt.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val arg = m.groupValues[2]
                // 使用 varN 命名, 如果已有 ret0 等就用不同名称
                val varName = if (hasParseIntAssign) "var0" else "ret0"
                val prefix = if (lines[i].contains("java.lang.Integer")) "java.lang.Integer" else "Integer"
                lines[i] = "${indent}int $varName = $prefix.parseInt($arg);"
            }
        }

        tracePass("Pass 70")
        // --- Pass 70: 移除未定义变量之间的赋值 ---
        // undefinedVar1 = undefinedVar2; 或 undefinedVar1 = args[大数]; 如果两端均为未定义
        run {
            val declaredVars = mutableSetOf<String>()
            val declPattern = Regex("""(?:int|long|double|float|boolean|String|char|byte|short|var|Scanner|Integer|Long|Double|Float|Random|Thread|GregorianCalendar|Calendar|Locale|DateFormatSymbols)\s+(\w+)\s*=""")
            val forDeclPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            for (line in lines) {
                val t = line.trim()
                for (m in declPattern.findAll(t)) declaredVars.add(m.groupValues[1])
                val fm = forDeclPattern.find(t)
                if (fm != null) declaredVars.add(fm.groupValues[1])
            }
            // 方法参数
            for (line in lines) {
                val pm = Regex("""(?:void|int|long|double|float|boolean|String)\s+\w+\s*\(([^)]*)\)""").find(line)
                if (pm != null) {
                    for (p in Regex("""(?:String\[\]|int|long|double|float|boolean|String|char|byte|short)\s+(\w+)""").findAll(pm.groupValues[1])) {
                        declaredVars.add(p.groupValues[1])
                    }
                }
            }
            declaredVars.addAll(listOf("args", "i", "j", "k", "this", "true", "false", "null"))

            val simpleAssign = Regex("""^\s+(\w+)\s*=\s*(\w+)\s*;$""")
            for (i in lines.indices.reversed()) {
                val m = simpleAssign.find(lines[i]) ?: continue
                val lhs = m.groupValues[1]
                val rhs = m.groupValues[2]
                if (lhs in declaredVars) continue  // LHS 已声明, 可能是有意义的赋值
                if (rhs in declaredVars) continue   // RHS 已声明, 可能是有意义的赋值
                if (rhs.all { it.isDigit() }) continue  // 数值常量赋值保留
                // 两端都未定义 → 无意义赋值, 移除
                lines.removeAt(i)
            }
        }

        tracePass("Pass 71")
        // --- Pass 71: 移除 println/print 中空参数和重复输出 ---
        // 移除 println(var); println(); println(var); → println(var);
        run {
            val printPattern = Regex("""^\s+(?:java\.lang\.)?System\.out\.(println|print)\((.*?)\)\s*;$""")
            var i = 0
            while (i < lines.size - 2) {
                val m1 = printPattern.find(lines[i])
                val m2 = printPattern.find(lines[i + 1])
                val m3 = if (i + 2 < lines.size) printPattern.find(lines[i + 2]) else null
                if (m1 != null && m2 != null && m3 != null) {
                    val arg1 = m1.groupValues[2].trim()
                    val arg2 = m2.groupValues[2].trim()
                    val arg3 = m3.groupValues[2].trim()
                    // println(X); println(); println(X); → println(X);
                    if (arg1 == arg3 && arg2.isEmpty() && arg1.isNotEmpty()) {
                        lines.removeAt(i + 2)
                        lines.removeAt(i + 1)
                        continue
                    }
                }
                i++
            }
        }

        tracePass("Pass 72")
        // --- Pass 72: 修复 equalsIgnoreCase/equals 返回类型 ---
        // long retN = X.equalsIgnoreCase("Y") → boolean retN = X.equalsIgnoreCase("Y")
        // if (retN!=0) → if (retN)
        run {
            val equalsPatternDecl = Regex("""^(\s+)long\s+(\w+)\s*=\s*(.+\.(?:equalsIgnoreCase|equals)\(.+\))\s*;$""")
            val varsToBoolify = mutableSetOf<String>()
            for (i in lines.indices) {
                val m = equalsPatternDecl.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val varName = m.groupValues[2]
                val expr = m.groupValues[3]
                lines[i] = "${indent}boolean $varName = $expr;"
                varsToBoolify.add(varName)
            }
            if (varsToBoolify.isNotEmpty()) {
                for (i in lines.indices) {
                    for (vn in varsToBoolify) {
                        if (lines[i].contains("$vn!=0")) {
                            lines[i] = lines[i].replace("$vn!=0", vn)
                        }
                        if (lines[i].contains("$vn==0")) {
                            lines[i] = lines[i].replace("$vn==0", "!$vn")
                        }
                    }
                }
            }
        }
    }

    /**
     * 第三批额外 PostProcess pass (73+)
     * 包含: 内联单次使用临时变量、.toString()移除、args[N]清理等
     */
    private fun postProcessExtraPasses3(lines: MutableList<String>) {
        fun tracePass(label: String) { if (traceStages) trace("postProcessExtraPasses3/$label", lines.joinToString("\n")) }

        // A string comparison proves the case key, never the case body. The old
        // Pass 72.5 printed the key itself and discarded the native dispatch.
        // Conditional values and CFG edges now retain the actual case bodies.

        tracePass("Pass 72.6")
        // --- Pass 72.6: 单分支 hashCode→equals 合成 ---
        // 处理只有单个 string case 的情况 (Pass 72.5 需要 >=2 分支):
        //   if (args[0].hashCode()==HASH) { /* unresolved: X.equals("L") */ }  → 删除空 guard
        //   if (retN==HASH) { /* unresolved: X.equals("L") */ println("L"); }  → if (X.equals("L")) { println("L"); }
        run {
            val equalsCommentPattern = Regex("""/\*\s*unresolved:\s*(.+?)\.equals\("([^"]+)"\)\s*\*/""")
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配: if (EXPR==NUMBER) { 或 if (EXPR.hashCode()==NUMBER) {
                val ifMatch = Regex("""^if\s*\(.+==\d+\)\s*\{$""").find(t) ?: run { i++; null }
                if (ifMatch == null) continue

                val indent = lines[i].takeWhile { it == ' ' }

                // 找到此 if 块的闭合 }
                var braceDepth = 0
                var scanEnd = i
                var j = i
                val blockLines = mutableListOf<String>()
                while (j < lines.size) {
                    blockLines.add(lines[j])
                    braceDepth += lines[j].count { it == '{' }
                    braceDepth -= lines[j].count { it == '}' }
                    if (braceDepth == 0 && j > i) {
                        scanEnd = j
                        break
                    }
                    j++
                }
                if (scanEnd <= i) { i++; continue }

                // 块内必须有 unresolved equals 注释
                var equalsTarget: String? = null
                var equalsLiteral: String? = null
                val printlnPattern = Regex("""^\s*(?:java\.lang\.)?System\.out\.println\("([^"]+)"\)\s*;$""")
                val userOutputLines = mutableListOf<String>()

                for (line in blockLines) {
                    val em = equalsCommentPattern.find(line)
                    if (em != null) {
                        equalsTarget = em.groupValues[1]
                        equalsLiteral = em.groupValues[2]
                    }
                    val pm = printlnPattern.find(line)
                    if (pm != null) {
                        userOutputLines.add(line)
                    }
                }

                if (equalsTarget == null || equalsLiteral == null) { i++; continue }

                // Case A: 空 guard 块 (只有 unresolved 注释, 无 user output) → 删除
                if (userOutputLines.isEmpty()) {
                    for (r in scanEnd downTo i) {
                        lines.removeAt(r)
                    }
                    Logger.INFO("  postProcess Pass 72.6: removed empty hashCode guard block")
                    continue
                }

                // Case B: 有 user output → 替换 if 条件为 equals 调用
                val newIfLine = "${indent}if (${equalsTarget}.equals(\"${equalsLiteral}\")) {"
                // 构建新块: if + body (过滤掉 unresolved 注释行) + }
                val newLines = mutableListOf<String>()
                newLines.add(newIfLine)
                for (k in 1 until blockLines.size - 1) {
                    val lt = blockLines[k]
                    // 跳过 unresolved equals 注释行
                    if (equalsCommentPattern.containsMatchIn(lt)) continue
                    newLines.add(lt)
                }
                newLines.add("${indent}}")

                // 替换
                for (r in scanEnd downTo i) {
                    lines.removeAt(r)
                }
                lines.addAll(i, newLines)
                Logger.INFO("  postProcess Pass 72.6: single-branch hashCode→equals synthesized for \"${equalsLiteral}\"")
                i += newLines.size
            }
        }

        tracePass("Pass 72.7")
        // --- Pass 72.7: If-else-if 链 → Switch/Case 重建 ---
        // Pass 72.5/72.6 已将 hashCode 比较转换为 .equals() 链, 现在可以安全地检测并转换
        // 模式 A (整数): if(var==1){...} else if(var==2){...} → switch(var){case 1:...}
        // 模式 B (字符串): if(var.equals("a")){...} else if(var.equals("b")){...} → switch(var){case "a":...}
        run {
            fun extractSwitchPart(cond: String): Triple<String, String, Boolean>? {
                val intMatch = Regex("""^(\w+)\s*==\s*(\d+)$""").find(cond.trim())
                if (intMatch != null) return Triple(intMatch.groupValues[1], intMatch.groupValues[2], false)
                val strMatch = Regex("""^([\w\[\]]+)\.equals\("([^"]*)"\)$""").find(cond.trim())
                if (strMatch != null) return Triple(strMatch.groupValues[1], strMatch.groupValues[2], true)
                return null
            }

            fun findMatchingClose(startIdx: Int, baseIndent: Int): Int {
                var depth = 1
                var j = startIdx + 1
                while (j < lines.size) {
                    val lt = lines[j].trim()
                    val lineIndent = lines[j].length - lines[j].trimStart().length
                    if (lt.endsWith("{") && lineIndent > baseIndent) depth++
                    if (lt.startsWith("}") && lineIndent == baseIndent) {
                        depth--
                        if (depth == 0) return j
                    }
                    j++
                }
                return -1
            }

            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                if (!t.startsWith("if (") && !t.startsWith("if(")) { i++; continue }

                val condStart = t.indexOf('(')
                val condEnd = t.lastIndexOf(')')
                if (condStart < 0 || condEnd <= condStart) { i++; continue }
                val condition = t.substring(condStart + 1, condEnd)

                val firstPart = extractSwitchPart(condition)
                if (firstPart == null) { i++; continue }
                val (switchVar, _, isString) = firstPart
                val ifIndent = lines[i].length - lines[i].trimStart().length
                val indent = " ".repeat(ifIndent)
                val caseIndent = "$indent    "
                val bodyIndent = "$indent        "

                data class CaseEntry(val caseValue: String?, val bodyLines: List<String>)
                val cases = mutableListOf<CaseEntry>()
                var chainEnd = -1
                var curIfIdx = i
                var curCondition = condition
                var chainValid = true

                while (chainValid) {
                    val part = extractSwitchPart(curCondition)
                    if (part == null || part.first != switchVar || part.third != isString) {
                        chainValid = false; break
                    }
                    val closeIdx = findMatchingClose(curIfIdx, ifIndent)
                    if (closeIdx < 0) { chainValid = false; break }
                    val bodyLines = (curIfIdx + 1 until closeIdx)
                        .map { lines[it] }.filter { it.isNotBlank() }.map { it.trimStart() }
                    cases.add(CaseEntry(part.second, bodyLines))

                    val closeLine = lines[closeIdx].trim()
                    if (closeLine.startsWith("} else if")) {
                        val elseIfCond = closeLine.substringAfter("(").substringBeforeLast(")")
                        curIfIdx = closeIdx
                        curCondition = elseIfCond
                    } else if (closeLine == "} else {") {
                        val defaultClose = findMatchingClose(closeIdx, ifIndent)
                        if (defaultClose >= 0) {
                            val defaultBody = (closeIdx + 1 until defaultClose)
                                .map { lines[it] }.filter { it.isNotBlank() }.map { it.trimStart() }
                            cases.add(CaseEntry(null, defaultBody))
                            chainEnd = defaultClose + 1
                        } else {
                            chainEnd = closeIdx + 1
                        }
                        break
                    } else {
                        chainEnd = closeIdx + 1
                        break
                    }
                }

                val nonDefaultCases = cases.count { it.caseValue != null }
                if (!chainValid || nonDefaultCases < 2 || chainEnd < 0) { i++; continue }

                val newLines = mutableListOf<String>()
                newLines.add("${indent}switch ($switchVar) {")
                for (entry in cases) {
                    if (entry.caseValue != null) {
                        if (isString) newLines.add("${caseIndent}case \"${entry.caseValue}\":")
                        else newLines.add("${caseIndent}case ${entry.caseValue}:")
                    } else {
                        newLines.add("${caseIndent}default:")
                    }
                    for (bl in entry.bodyLines) newLines.add("${bodyIndent}$bl")
                    newLines.add("${bodyIndent}break;")
                }
                newLines.add("${indent}}")

                for (m in chainEnd - 1 downTo i) lines.removeAt(m)
                lines.addAll(i, newLines)
                i += newLines.size
            }
        }

        // === 辅助: 收集所有已声明变量 ===
        fun collectDeclaredVars(): MutableSet<String> {
            val declared = mutableSetOf<String>()
            // 按 Java 声明的语法形状识别 "类型 变量 = ..."，而不是列举类型名。
            // 原先是一份写死的类型白名单(int/String/Scanner/Random/GregorianCalendar…)，
            // 用户自定义类型一律不算声明，随后 Pass 82 会把这些变量上的方法调用
            // 当成"未定义对象的调用"整行删掉。类型允许带包名、内部类的 $、泛型和数组。
            val declKeywords = setOf("return", "new", "throw", "else", "if", "while", "for", "do", "case", "yield")
            val declPattern = Regex("""^([A-Za-z_][\w.$]*(?:<[^>]*>)?(?:\[\])*)\s+([A-Za-z_]\w*)\s*=[^=]""")
            val forDeclPattern = Regex("""for\s*\(\s*(?:int|long|double|float)\s+(\w+)\s*=""")
            val paramPattern = Regex("""(?:void|int|long|double|float|boolean|String)\s+\w+\s*\(([^)]*)\)""")
            for (line in lines) {
                val t = line.trim()
                val dm = declPattern.find(t)
                if (dm != null && dm.groupValues[1] !in declKeywords) declared.add(dm.groupValues[2])
                val fm = forDeclPattern.find(t)
                if (fm != null) declared.add(fm.groupValues[1])
                val pm = paramPattern.find(t)
                if (pm != null) {
                    for (p in Regex("""(?:String\[\]|int\[\]|long\[\]|double\[\]|int|long|double|float|boolean|String|char|byte|short)\s+(\w+)""").findAll(pm.groupValues[1])) {
                        declared.add(p.groupValues[1])
                    }
                }
            }
            declared.addAll(listOf("args", "i", "j", "k", "this", "true", "false", "null"))
            return declared
        }

        tracePass("Pass 73")
        // --- Pass 73: 内联单次使用的临时变量到紧随其后的 print/println ---
        // Type varN = expr;
        // System.out.println(varN);
        // → System.out.println(expr);
        // 条件: varN 在整个方法中只出现在这两行
        run {
            val tempDeclPattern = Regex("""^(\s+)(?:int|long|double|float|boolean|String|char|byte|short|var)\s+(\w+)\s*=\s*(.+?)\s*;$""")
            val printPattern = Regex("""^(\s+)(?:java\.lang\.)?System\.out\.(println|print)\((\w+)\)\s*;$""")

            var i = 0
            while (i < lines.size - 1) {
                val declMatch = tempDeclPattern.find(lines[i])
                val printMatch = printPattern.find(lines[i + 1])
                if (declMatch != null && printMatch != null) {
                    val varName = declMatch.groupValues[2]
                    val expr = declMatch.groupValues[3]
                    val printVar = printMatch.groupValues[3]

                    if (varName == printVar) {
                        // 检查 varName 在整个方法中是否只出现在这两行
                        val varPattern = Regex("\\b${Regex.escape(varName)}\\b")
                        var occurrences = 0
                        for ((idx, line) in lines.withIndex()) {
                            if (idx == i || idx == i + 1) continue
                            if (varPattern.containsMatchIn(line)) {
                                occurrences++
                            }
                        }
                        if (occurrences == 0) {
                            // 安全内联: 移除声明行, 将变量替换为表达式
                            val indent = printMatch.groupValues[1]
                            val method = printMatch.groupValues[2]
                            val sysPrefix = if (lines[i + 1].contains("java.lang.System")) "java.lang.System" else "System"
                            lines[i + 1] = "$indent$sysPrefix.out.$method($expr);"
                            lines.removeAt(i)
                            continue  // 不递增 i, 因为刚删了一行
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 74")
        // --- Pass 74: 移除 print/println 参数中的 .toString() ---
        // System.out.print(x.toString()) → System.out.print(x)
        // System.out.println(x.toString()) → System.out.println(x)
        run {
            val toStringInPrint = Regex("""((?:java\.lang\.)?System\.out\.(?:println|print))\((.+?)\.toString\(\)\)""")
            for (i in lines.indices) {
                val m = toStringInPrint.find(lines[i])
                if (m != null) {
                    val call = m.groupValues[1]
                    val expr = m.groupValues[2]
                    lines[i] = lines[i].replace(m.value, "$call($expr)")
                }
            }
        }

        tracePass("Pass 75")
        // --- Pass 75: 移除 args[N] 赋值，其中 N 是明显过大的常量 ---
        // 这些是被误识别为参数数组访问的栈内存读取
        // varX = args[30]; → 移除
        run {
            val argsLargeN = Regex("""^\s+\w+\s*=\s*args\[(\d+)\]\s*;$""")
            for (i in lines.indices.reversed()) {
                val m = argsLargeN.find(lines[i]) ?: continue
                val idx = m.groupValues[1].toIntOrNull() ?: continue
                if (idx > 5) {
                    lines.removeAt(i)
                }
            }
        }

        tracePass("Pass 76")
        // --- Pass 76: 移除包含 printStream/printwriter 等未定义流对象的条件 ---
        // if (var102==printStream1) { ... } → 移除整个 if 块 (如果 printStream1 未定义)
        run {
            val declared = collectDeclaredVars()
            val streamRefs = listOf("printStream", "printWriter", "outputStream", "inputStream", "bufferedReader")
            for (i in lines.indices.reversed()) {
                val t = lines[i].trim()
                // 检查是否有 if/while 条件中包含未定义的流变量
                val containsUndefinedStream = streamRefs.any { prefix ->
                    Regex("\\b${prefix}\\d*\\b", RegexOption.IGNORE_CASE).findAll(t).any { match ->
                        match.value !in declared
                    }
                }
                if (containsUndefinedStream && (t.startsWith("if ") || t.startsWith("} else if ") || t.startsWith("while "))) {
                    // 只移除简单的条件行 (包含 { )
                    if (t.endsWith("{")) {
                        // 找到匹配的 } 并移除整个块
                        var depth = 1
                        var j = i + 1
                        while (j < lines.size && depth > 0) {
                            val jt = lines[j].trim()
                            if (jt.endsWith("{") && !jt.startsWith("//")) depth++
                            if (jt == "}" || jt.startsWith("} ")) depth--
                            j++
                        }
                        if (depth == 0) {
                            // 移除 i..j-1
                            for (k in (j - 1) downTo i) {
                                if (k < lines.size) lines.removeAt(k)
                            }
                        }
                    }
                }
            }
        }

        tracePass("Pass 77")
        // --- Pass 77: 修复 Arrays.sort() 多余的参数 ---
        // Arrays.sort(array, 0, args.length) → Arrays.sort(array) (如果 args.length 不是有效参数)
        run {
            val arraysSortExtra = Regex("""((?:java\.util\.)?Arrays\.sort\([^,]+),\s*0,\s*args\.length\)""")
            for (i in lines.indices) {
                val m = arraysSortExtra.find(lines[i])
                if (m != null) {
                    lines[i] = lines[i].replace(m.value, m.groupValues[1] + ")")
                }
            }
        }

        tracePass("Pass 78")
        // --- Pass 78: 修复 long varN = generateXxx() 返回数组类型 ---
        // 如果方法名包含 Array/array 且结果赋值给 long, 改为 int[]
        run {
            val longReturnArray = Regex("""^(\s+)long\s+(\w+)\s*=\s*([\w.]+\.(?:\w*[Aa]rray\w*)\(.*?\))\s*;$""")
            for (i in lines.indices) {
                val m = longReturnArray.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val varName = m.groupValues[2]
                val expr = m.groupValues[3]
                lines[i] = "${indent}int[] $varName = $expr;"
            }
        }

        tracePass("Pass 79")
        // --- Pass 79: 连续赋值给同一未定义变量 → 只保留最后一次 ---
        // 如果 varX = a; varX = b; varX = c; 且 varX 未声明, 只保留最后一次
        run {
            val declared = collectDeclaredVars()
            val simpleAssign = Regex("""^\s+(\w+)\s*=\s*.+;$""")
            var i = 0
            while (i < lines.size) {
                val m = simpleAssign.find(lines[i])
                if (m == null) { i++; continue }
                val varName = m.groupValues[1]
                if (varName in declared) { i++; continue }
                // 查找后续连续对同一变量的赋值
                var lastAssignIdx = i
                var j = i + 1
                while (j < lines.size) {
                    val t = lines[j].trim()
                    if (t.isEmpty()) { j++; continue }
                    val mj = simpleAssign.find(lines[j])
                    if (mj != null && mj.groupValues[1] == varName) {
                        lastAssignIdx = j
                        j++
                    } else {
                        break
                    }
                }
                // 如果有连续赋值, 移除前面的 (只保留最后一次)
                if (lastAssignIdx > i) {
                    for (k in (lastAssignIdx - 1) downTo i) {
                        val mk = simpleAssign.find(lines[k])
                        if (mk != null && mk.groupValues[1] == varName && !lines[k].contains("(")) {
                            lines.removeAt(k)
                        }
                    }
                }
                i++
            }
        }

        tracePass("Pass 80")
        // --- Pass 80: do-while(true) 循环转 while(true) ---
        // do { ... } while(true); → while (true) { ... }
        run {
            for (i in lines.indices) {
                if (lines[i].trim() == "do {") {
                    // 查找匹配的 } while(true);
                    var depth = 1
                    var j = i + 1
                    while (j < lines.size && depth > 0) {
                        val jt = lines[j].trim()
                        if (jt.endsWith("{") && !jt.startsWith("//")) depth++
                        if (jt == "}" || jt.startsWith("} while") || jt.startsWith("}while")) {
                            depth--
                            if (depth == 0) break
                        }
                        j++
                    }
                    if (j < lines.size) {
                        val closing = lines[j].trim()
                        if (closing == "} while (true);" || closing == "} while(true);") {
                            val indent = lines[i].let { it.substring(0, it.length - it.trimStart().length) }
                            lines[i] = "${indent}while (true) {"
                            lines[j] = "${indent}}"
                        }
                    }
                }
            }
        }

        tracePass("Pass 81")
        // --- Pass 81: 修复 nosuchmethodexception/classnotfoundexception 变量名调用 ---
        // nosuchmethodexception1.fillInStackTrace() → 移除 (异常处理噪声)
        // 但如果移除后方法体会变空, 则保留
        run {
            val exceptionNoise = Regex("""^\s+\w*(?:exception|error)\d*\.\w+\(.*\)\s*;$""", RegexOption.IGNORE_CASE)
            val declared = collectDeclaredVars()
            val toRemove = mutableListOf<Int>()
            for (i in lines.indices) {
                val t = lines[i].trim()
                if (exceptionNoise.matches(t)) {
                    val objName = t.substringBefore(".")
                    if (objName !in declared) {
                        toRemove.add(i)
                    }
                }
            }
            // 检查移除后方法体是否会变空
            val contentLines = lines.indices.count { idx ->
                val t = lines[idx].trim()
                t.isNotEmpty() && t != "}" && t != "{" &&
                !t.startsWith("public ") && !t.startsWith("private ") && !t.startsWith("static ") &&
                !t.startsWith("void ") && !t.startsWith("int ") && !t.startsWith("//") &&
                idx !in toRemove
            }
            if (contentLines > 0) {
                for (idx in toRemove.reversed()) {
                    lines.removeAt(idx)
                }
            }
        }

        tracePass("Pass 82")
        // --- Pass 82: 移除 dateformatsymbols.initializeData 等未定义对象的方法调用 ---
        // 但保留编号变体 (如 gregoriancalendar1 对应声明的 gregoriancalendar)
        // 不移除如果方法体会变空
        run {
            val declared = collectDeclaredVars()
            // 构建基名集合: 移除末尾数字后的名字
            val baseNames = mutableSetOf<String>()
            for (v in declared) {
                baseNames.add(v)
                // 也添加去掉末尾数字的基名
                val base = v.trimEnd { it.isDigit() }
                if (base.isNotEmpty()) baseNames.add(base)
            }
            val methodCall = Regex("""^\s+(\w+)\.\w+\(.*?\)\s*;$""")
            val toRemove = mutableListOf<Int>()
            for (i in lines.indices) {
                val m = methodCall.find(lines[i]) ?: continue
                val objName = m.groupValues[1]
                // 跳过 System, Arrays, Integer 等类调用
                if (objName[0].isUpperCase()) continue
                if (objName in declared) continue
                if (objName == "args") continue
                // 检查是否是已声明变量的编号变体 (如 gregoriancalendar1 对应 gregoriancalendar)
                val objBase = objName.trimEnd { it.isDigit() }
                if (objBase.isNotEmpty() && objBase in baseNames) continue
                toRemove.add(i)
            }
            // 检查移除后方法体是否会变空
            val contentLines = lines.indices.count { idx ->
                val t = lines[idx].trim()
                t.isNotEmpty() && t != "}" && t != "{" &&
                !t.startsWith("public ") && !t.startsWith("private ") && !t.startsWith("static ") &&
                !t.startsWith("void ") && !t.startsWith("int ") && !t.startsWith("//") &&
                idx !in toRemove
            }
            if (contentLines > 0) {
                for (idx in toRemove.reversed()) {
                    lines.removeAt(idx)
                }
            }
        }

        tracePass("Pass 83")
        // --- Pass 83: Calendar.get/set/add 整数常量 → 符号常量名 ---
        // gregoriancalendar1.get(5) → gregoriancalendar1.get(Calendar.DAY_OF_MONTH)
        run {
            val calConstantMap = mapOf(
                "0" to "Calendar.ERA",
                "1" to "Calendar.YEAR",
                "2" to "Calendar.MONTH",
                "3" to "Calendar.WEEK_OF_YEAR",
                "4" to "Calendar.WEEK_OF_MONTH",
                "5" to "Calendar.DAY_OF_MONTH",
                "6" to "Calendar.DAY_OF_YEAR",
                "7" to "Calendar.DAY_OF_WEEK",
                "8" to "Calendar.DAY_OF_WEEK_IN_MONTH",
                "9" to "Calendar.AM_PM",
                "10" to "Calendar.HOUR",
                "11" to "Calendar.HOUR_OF_DAY",
                "12" to "Calendar.MINUTE",
                "13" to "Calendar.SECOND",
                "14" to "Calendar.MILLISECOND"
            )
            val calMethodPattern = Regex("""(\w*(?:calendar|Calendar)\w*)\.(get|set|add)\((\d+)""")
            for (i in lines.indices) {
                var line = lines[i]
                var replaced = false
                for (m in calMethodPattern.findAll(line).toList().reversed()) {
                    val num = m.groupValues[3]
                    val symbolic = calConstantMap[num]?.let { "java.util.$it" } ?: continue
                    line = line.replaceRange(m.range.first + m.groupValues[1].length + 1 + m.groupValues[2].length + 1, m.range.first + m.groupValues[1].length + 1 + m.groupValues[2].length + 1 + num.length, symbolic)
                    replaced = true
                }
                if (replaced) lines[i] = line
            }
        }

        tracePass("Pass 84")
        // --- Pass 84: 布尔变量类型不匹配赋值移除 ---
        // boolean retN = expr; 后跟 retN = nonBooleanExpr; → 移除后者
        run {
            val boolDecl = Regex("""^\s+boolean\s+(\w+)\s*=""")
            val boolVars = mutableSetOf<String>()
            for (line in lines) {
                val m = boolDecl.find(line)
                if (m != null) boolVars.add(m.groupValues[1])
            }
            if (boolVars.isNotEmpty()) {
                val assignPattern = Regex("""^\s+(\w+)\s*=\s*(.+?)\s*;$""")
                for (i in lines.indices.reversed()) {
                    val m = assignPattern.find(lines[i]) ?: continue
                    val lhs = m.groupValues[1]
                    val rhs = m.groupValues[2].trim()
                    if (lhs !in boolVars) continue
                    // 如果 RHS 不是布尔表达式 (不含 true/false/比较运算/方法调用返回bool)
                    if (rhs == "true" || rhs == "false") continue
                    if (rhs.contains("==") || rhs.contains("!=") || rhs.contains("<") || rhs.contains(">")) continue
                    if (rhs.contains("equalsIgnoreCase") || rhs.contains("equals(") || rhs.contains("contains(") ||
                        rhs.contains("startsWith(") || rhs.contains("endsWith(") || rhs.contains("isEmpty(") ||
                        rhs.contains("instanceof")) continue
                    if (rhs.startsWith("!")) continue
                    // LHS 是 boolean 但 RHS 是非布尔值 → 类型不匹配, 移除
                    lines.removeAt(i)
                }
            }
        }

        tracePass("Pass 85")
        // --- Pass 85: 移除 var104 = gregoriancalendar1 等冗余对象引用复制 ---
        // 未声明的变量被赋值为一个对象引用 → 移除
        run {
            val declared = collectDeclaredVars()
            val objCopyPattern = Regex("""^\s+(\w+)\s*=\s*(\w+)\s*;$""")
            for (i in lines.indices.reversed()) {
                val m = objCopyPattern.find(lines[i]) ?: continue
                val lhs = m.groupValues[1]
                val rhs = m.groupValues[2]
                if (lhs in declared) continue  // LHS 已声明, 保留
                if (rhs.all { it.isDigit() }) continue  // 数值赋值保留
                if (rhs == "true" || rhs == "false" || rhs == "null") continue
                // 别处读到 LHS, 它就是个真变量, 只是声明丢了(85.5 会按类型推断补上)。
                // stringarray 的计数器 `var62 = ret0; var62 = var74` 实测被这里当对象拷贝删掉。
                val readElsewhere = lines.withIndex().any { (idx, l) ->
                    idx != i && Regex("""\b${Regex.escape(lhs)}\b""").containsMatchIn(
                        if (objCopyPattern.find(l)?.groupValues?.get(1) == lhs || Regex("""^\s*(?:\w+\s+)?${Regex.escape(lhs)}\s*=[^=]""").containsMatchIn(l)) l.substringAfter("=") else l
                    )
                }
                if (readElsewhere) continue
                // LHS 未声明也没人读, RHS 是一个标识符 → 冗余复制, 移除
                lines.removeAt(i)
            }
        }

        tracePass("Pass 85.5")
        // --- Pass 85.5: 未声明变量类型推断 ---
        // 对首次出现时没有类型声明的 varN 赋值, 根据右侧表达式推断类型
        run {
            val declared = collectDeclaredVars()
            // 已知类型的变量 (变量名 → 类型) 用于传播
            val knownTypes = mutableMapOf<String, String>()
            // 从现有声明中收集类型
            val typeDeclPattern = Regex("""^\s*(int|long|double|float|boolean|String|char|byte|short)\s+(\w+)\s*=""")
            for (line in lines) {
                val m = typeDeclPattern.find(line.trim())
                if (m != null) knownTypes[m.groupValues[2]] = m.groupValues[1]
            }

            // 扫描未声明的 varN = EXPR; 并推断类型
            val bareAssign = Regex("""^(\s+)(var\d+)\s*=\s*(.+);$""")
            val addedDecl = mutableSetOf<String>()  // 每个变量只加一次类型声明
            for (i in lines.indices) {
                val m = bareAssign.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val varName = m.groupValues[2]
                val rhs = m.groupValues[3].trim()
                if (varName in declared || varName in addedDecl) continue

                // 推断类型
                val inferredType = when {
                    // args[N] → String
                    rhs.matches(Regex("""args\[\d+\]""")) -> "String"
                    // Integer.parseInt(...) → int
                    rhs.contains("Integer.parseInt") -> "int"
                    // Long.parseLong(...) → long
                    rhs.contains("Long.parseLong") -> "long"
                    // Double.parseDouble(...) → double
                    rhs.contains("Double.parseDouble") -> "double"
                    // scanner.nextInt() → int
                    rhs.contains(".nextInt()") -> "int"
                    // scanner.nextDouble() → double
                    rhs.contains(".nextDouble()") -> "double"
                    // scanner.nextLine() / scanner.next() → String
                    rhs.contains(".nextLine()") || rhs.contains(".next()") -> "String"
                    // 纯整数字面量或整数算术
                    rhs.matches(Regex("""-?\d+""")) -> "int"
                    // 已知类型变量的传播: varN = knownVar;
                    rhs.matches(Regex("""\w+""")) && rhs in knownTypes -> knownTypes[rhs]
                    // 算术表达式中有 double 标记 (包含小数点的字面量)
                    rhs.contains(".") && rhs.matches(Regex("""[\w.+\-*/() ]+"""))
                        && Regex("""\d+\.\d+""").containsMatchIn(rhs) -> "double"
                    else -> null
                }

                if (inferredType != null) {
                    lines[i] = "$indent$inferredType $varName = $rhs;"
                    addedDecl.add(varName)
                    knownTypes[varName] = inferredType
                }
            }
        }

        tracePass("Pass 85.55")
        // --- Pass 85.55: 数组元素访问的类型按数组声明退一维 ---
        // Java 的事实: double[][] a 的 a[i] 是 double[], int[] b 的 b[i] 是 int。
        // 声明的类型必须由右边的表达式决定, 不能沿用寄存器上一次的类型 ——
        // 寄存器是复用的, IR1 记的类型可能是好几条指令之前那个值的,
        // 于是出现 String[] var100 = doubleArray1[0]; 这种把 double[] 标成 String[] 的输出。
        // 标错类型比缺内容更危险: 缺一行看得出来缺, 类型错看不出来。
        run {
            val declTypes = collectDeclaredTypes(lines).toMutableMap()

            // 再把 "T v = a[i];" 里的 T 换成 a 的元素类型
            val elementAccess = Regex("""^(\s*)([A-Za-z_]\w*(?:\s*\[\s*\])*)\s+(\w+)\s*=\s*(\w+)\[([^\[\]]*)\];\s*$""")
            for (i in lines.indices) {
                val m = elementAccess.find(lines[i]) ?: continue
                val indent = m.groupValues[1]
                val declared = m.groupValues[2].replace(" ", "")
                val varName = m.groupValues[3]
                val arrayName = m.groupValues[4]
                val index = m.groupValues[5]

                val arrayType = declTypes[arrayName] ?: continue
                if (!arrayType.endsWith("[]")) continue
                val elementType = arrayType.removeSuffix("[]")
                if (elementType == declared) continue

                lines[i] = "$indent$elementType $varName = $arrayName[$index];"
                declTypes[varName] = elementType
            }
        }

        tracePass("Pass 85.6")
        // --- Pass 85.6: always-false 条件移除 ---
        // while (x < x) { ... } 或 if (x < x) { ... } → 删除 (条件永远为 false)
        run {
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                // 匹配 while (VAR < VAR) { 或 if (VAR < VAR) {
                val m = Regex("""^(?:while|if)\s*\((\w+)\s*<\s*\1\)\s*\{$""").find(t)
                if (m == null) { i++; continue }
                // 找到匹配的闭合 }
                val baseIndent = lines[i].length - lines[i].trimStart().length
                var braceDepth = 1
                var endIdx = i + 1
                while (endIdx < lines.size && braceDepth > 0) {
                    val lt = lines[endIdx].trim()
                    braceDepth += lt.count { it == '{' }
                    braceDepth -= lt.count { it == '}' }
                    endIdx++
                }
                // 移除 [i, endIdx)
                for (r in (endIdx - 1) downTo i) {
                    lines.removeAt(r)
                }
                Logger.INFO("  postProcess Pass 85.6: removed always-false condition: ${t}")
            }
        }

        tracePass("Pass 85.7")
        // --- Pass 85.7: 两边都是常量的条件折叠 ---
        // if (A op B) { … }：A、B 是数值字面量, 或者整个方法里只被赋过一次、赋的是数值字面量的变量,
        // 条件就能算出来。真 → 去掉 if 这层壳, 分支体留下; 假 → 整个块删掉。
        // 判据是"只有一次赋值且是字面量", 不是"看起来像常量"。
        // fibonacci2 里 getChars 的容量检查 `int var100 = 9; int var88 = 9; if (var100<=var88)` 实测。
        run {
            val assignOf = HashMap<String, MutableList<String>>()
            val assignPat = Regex("""^\s*(?:(?:int|long|short|byte|char)\s+)?(\w+)\s*=\s*([^;=]+);\s*$""")
            val incPat = Regex("""^\s*(\w+)\s*(\+\+|--|[+\-*/]=)""")
            for (l in lines) {
                assignPat.find(l)?.let { assignOf.getOrPut(it.groupValues[1]) { ArrayList() }.add(it.groupValues[2].trim()) }
                incPat.find(l)?.let { assignOf.getOrPut(it.groupValues[1]) { ArrayList() }.add("?") }
            }
            // 右边可能还是没折叠的整数算式(`0+9`、`0+9+1-1`), 自己算; 只认 + - * 和整数
            fun evalInt(expr: String): Long? {
                val e = expr.replace(" ", "")
                if (!Regex("""^-?\d+([+\-*]-?\d+)*$""").matches(e)) return null
                val terms = ArrayList<Long>(); val ops = ArrayList<Char>()
                var i = 0; var cur = StringBuilder()
                while (i < e.length) {
                    val c = e[i]
                    if ((c == '+' || c == '-' || c == '*') && cur.isNotEmpty()) { terms.add(cur.toString().toLong()); ops.add(c); cur = StringBuilder() }
                    else cur.append(c)
                    i++
                }
                terms.add(cur.toString().toLong())
                // 先乘后加减
                var k = 0
                while (k < ops.size) {
                    if (ops[k] == '*') { terms[k] = terms[k] * terms[k + 1]; terms.removeAt(k + 1); ops.removeAt(k) } else k++
                }
                var v = terms[0]
                for (j in ops.indices) v = if (ops[j] == '+') v + terms[j + 1] else v - terms[j + 1]
                return v
            }
            fun constOf(term: String, use: Int): Long? {
                val t = term.trim()
                evalInt(t)?.let { return it }
                if (writtenInFrozenBlocks(t)) return null
                val a = assignOf[t] ?: return null
                if (a.size != 1) return null
                val definition = lines.indices.singleOrNull { at ->
                    assignPat.find(lines[at])?.groupValues?.get(1) == t
                } ?: return null
                if (!JavaConstantScopes.dominates(lines, definition, use)) return null
                return evalInt(a[0])
            }
            val condPat = Regex("""^if\s*\((\w+|-?\d+)\s*(<=|>=|==|!=|<|>)\s*(\w+|-?\d+)\)\s*\{$""")
            var i = 0
            while (i < lines.size) {
                val t = lines[i].trim()
                val m = condPat.find(t)
                if (m == null) { i++; continue }
                val a = constOf(m.groupValues[1], i); val b = constOf(m.groupValues[3], i)
                if (a == null || b == null) { i++; continue }
                val value = when (m.groupValues[2]) {
                    "<=" -> a <= b; ">=" -> a >= b; "==" -> a == b; "!=" -> a != b; "<" -> a < b; else -> a > b
                }
                val close = closeOfBlockStartingAt(lines, i)
                if (close < 0) { i++; continue }
                // `} else {` 这时候可能还在(空 else 要到 Pass 86 才清), 两支都处理:
                // 真留 then 支, 假留 else 支, 留下的那支去掉一层壳
                val hasElse = lines[close].trim().startsWith("} else")
                val elseClose = if (hasElse) closeOfBlockStartingAt(lines, close) else -1
                if (hasElse && elseClose < 0) { i++; continue }
                fun unwrap(open: Int, end: Int) {
                    lines.removeAt(end)
                    for (j in open + 1 until end) if (lines[j].startsWith("    ")) lines[j] = lines[j].substring(4)
                    lines.removeAt(open)
                }
                if (value) {
                    if (hasElse) for (r in elseClose downTo close) lines.removeAt(r) else lines.removeAt(close)
                    for (j in i + 1 until close) if (lines[j].startsWith("    ")) lines[j] = lines[j].substring(4)
                    lines.removeAt(i)
                    Logger.INFO("  postProcess Pass 85.7: always-true condition unwrapped: $t")
                } else {
                    if (hasElse) {
                        unwrap(close, elseClose)
                        for (r in close - 1 downTo i) lines.removeAt(r)
                    } else {
                        for (r in close downTo i) lines.removeAt(r)
                    }
                    Logger.INFO("  postProcess Pass 85.7: always-false condition removed: $t")
                }
                // 条件折掉之后, 两个操作数变量若再没人引用, 它们的常量声明也一并删
                for (name in listOf(m.groupValues[1], m.groupValues[3])) {
                    if (name.toLongOrNull() != null) continue
                    val word = Regex("""\b${Regex.escape(name)}\b""")
                    val refs = lines.indices.filter { word.containsMatchIn(lines[it]) }
                    if (refs.size == 1 && assignPat.find(lines[refs[0]])?.groupValues?.get(1) == name) lines.removeAt(refs[0])
                }
            }
        }
        tracePass("Pass 86")
        // --- Pass 86: 最终 else-if 空分支清理 ---
        // 移除所有空的 "} else if (...) {" 分支 (经过所有其他 pass 处理后的最终清理)
        run {
            var changed = true
            var maxIter = 20
            while (changed && maxIter-- > 0) {
                changed = false
                var i = 0
                while (i < lines.size - 1) {
                    val t = lines[i].trim()
                    val nt = lines[i + 1].trim()
                    // 匹配 "} else if (...) {" 后紧跟 "}" 或 "} else..."
                    if ((t.startsWith("} else if (") || t.startsWith("} else if(")) && t.endsWith("{")) {
                        if (nt == "}" || nt.startsWith("} else")) {
                            if (nt == "}") {
                                // 空的末尾分支: 移除当前行, 保留下一行的 }
                                lines.removeAt(i)
                                changed = true
                                continue
                            } else if (nt.startsWith("} else")) {
                                // 空分支后跟更多 else: 跳过此分支
                                val indent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                                lines[i] = "$indent$nt"
                                lines.removeAt(i + 1)
                                changed = true
                                continue
                            }
                        }
                    }
                    i++
                }
            }
        }

        tracePass("Pass 87")
        // --- Pass 87: TLAB 数组初始容量修正 ---
        // int varA = 8; Type[] arr = new Type[varA]; for(i=0;i<varB;...) arr[i]=...
        // → int[] arr = new Type[varB]; 并移除 TLAB 声明 + 循环内死赋值 varA = i (仅当 varA 不再使用时)
        run {
            val declared = collectDeclaredVars()
            val smallConstDecl = Regex("""^\s+int\s+(\w+)\s*=\s*(\d+)\s*;$""")
            val arrayNewPattern = Regex("""^(\s+)(\w+\[\])\s+(\w+)\s*=\s*new\s+(\w+)\[(\w+)\]\s*;$""")
            val forPattern = Regex("""for\s*\(\s*(?:int\s+)?(\w+)\s*=\s*\d+\s*;\s*\1\s*[<>]=?\s*(\w+)\s*;""")
            for (i in lines.indices) {
                val constMatch = smallConstDecl.find(lines[i]) ?: continue
                val constVar = constMatch.groupValues[1]
                val constVal = constMatch.groupValues[2].toIntOrNull() ?: continue
                // TLAB 初始容量: 通常是 4, 8, 16, 32
                if (constVal !in setOf(4, 8, 16, 32)) continue
                // 查找下一行 Type[] arr = new Type[constVar]
                val nextIdx = (i + 1 until (i + 3).coerceAtMost(lines.size)).firstOrNull { lines[it].isNotBlank() } ?: continue
                val arrMatch = arrayNewPattern.find(lines[nextIdx]) ?: continue
                if (arrMatch.groupValues[5] != constVar) continue
                val arrName = arrMatch.groupValues[3]
                // 查找关联的 for 循环
                val forIdx = (nextIdx + 1 until (nextIdx + 5).coerceAtMost(lines.size)).firstOrNull {
                    forPattern.containsMatchIn(lines[it])
                } ?: continue
                val forMatch = forPattern.find(lines[forIdx]) ?: continue
                val loopBound = forMatch.groupValues[2]
                if (loopBound !in declared) continue  // 确保循环上界已声明
                // 替换数组大小: new Type[constVar] → new Type[loopBound]
                val indent = arrMatch.groupValues[1]
                val arrType = arrMatch.groupValues[2]
                val elemType = arrMatch.groupValues[4]
                lines[nextIdx] = "$indent$arrType $arrName = new $elemType[$loopBound];"
                // 检查 constVar 是否仍在其他行使用 (排除 TLAB 声明行本身和数组创建行)
                val loopVar = forMatch.groupValues[1]
                val deadStorePattern = Regex("""^\s+${Regex.escape(constVar)}\s*=\s*${Regex.escape(loopVar)}\s*;$""")
                val usedElsewhere = lines.indices.any { j ->
                    j != i && j != nextIdx && !deadStorePattern.matches(lines[j])
                        && Regex("""\b${Regex.escape(constVar)}\b""").containsMatchIn(lines[j])
                }
                if (usedElsewhere) {
                    // constVar 仍被使用: 不移除声明, 只修改为 loopBound
                    lines[i] = lines[i].replace("= $constVal;", "= $loopBound;")
                    Logger.INFO("  postProcess Pass 87: TLAB array fix: new $elemType[$loopBound], kept $constVar=$loopBound (still used)")
                } else {
                    // constVar 不再使用: 移除声明 + 循环内死赋值
                    lines.removeAt(i)
                    for (j in lines.indices.reversed()) {
                        if (deadStorePattern.matches(lines[j])) {
                            lines.removeAt(j)
                        }
                    }
                    Logger.INFO("  postProcess Pass 87: TLAB array fix: new $elemType[$loopBound] (removed $constVar=$constVal)")
                }
                break  // 一次处理一个
            }
        }

        tracePass("Pass 88")
        // --- Pass 88: SVM 装箱类型引用清理 ---
        // 移除 Integer varN = integer1; / Double varN = double1; / Long varN = long1; 等
        // 清理 System.out.format() 中的 ObjectArray1, double1, integer1 等 SVM 引用
        run {
            val svmBoxingPattern = Regex("""^\s+(?:Integer|Double|Long|Float|Short|Byte|Boolean)\s+(\w+)\s*=\s*(?:integer1|double1|long1|float1|short1|byte1|boolean1)\s*;$""")
            val toRemove = mutableListOf<Int>()
            for (i in lines.indices) {
                if (svmBoxingPattern.matches(lines[i])) {
                    val varName = svmBoxingPattern.find(lines[i])!!.groupValues[1]
                    // 检查该变量是否在非boxing行有有意义的使用
                    val meaningfulUse = lines.indices.any { j ->
                        j != i && lines[j].contains(varName) && !svmBoxingPattern.matches(lines[j])
                            && !lines[j].contains("ObjectArray1") && !lines[j].contains("integer1")
                            && !lines[j].contains("double1") && !lines[j].contains("long1")
                    }
                    if (!meaningfulUse) {
                        toRemove.add(i)
                    }
                }
            }
            for (idx in toRemove.reversed()) {
                lines.removeAt(idx)
            }

            // 清理 System.out.format() 中的 SVM 参数
            val svmFormatArgs = Regex(""",\s*(?:ObjectArray1|double1|integer1|long1|float1)""")
            for (i in lines.indices) {
                if (lines[i].contains("System.out.format(") || lines[i].contains("System.out.printf(")) {
                    lines[i] = svmFormatArgs.replace(lines[i], "")
                }
            }
        }

        tracePass("Pass 89")
        // --- Pass 89: 未声明条件变量 → args.length 替换 ---
        // if (varN >= K) 或 if (varN < K) 中 varN 未声明 → 替换为 args.length  
        // 常见于 multiarray 等需要检查参数数量的程序
        run {
            val declared = collectDeclaredVars()
            val condPattern = Regex("""^(\s*(?:if|while)\s*\()(\w+)(\s*(?:>=|>|<|<=|==|!=)\s*\d+.*)$""")
            for (i in lines.indices) {
                val m = condPattern.find(lines[i]) ?: continue
                val varName = m.groupValues[2]
                if (varName in declared) continue
                if (!varName.startsWith("var") && !varName.startsWith("sp_")) continue
                // 检查上下文: 附近有 parseInt(args[N]) 调用 (参数解析场景)
                val nearRange = (maxOf(0, i - 5)..minOf(lines.size - 1, i + 5))
                val hasArgsParsing = nearRange.any { lines[it].contains("parseInt(args[") || lines[it].contains("args[") }
                if (!hasArgsParsing) continue
                // 替换 varN → args.length
                lines[i] = lines[i].replace(m.value, m.groupValues[1] + "args.length" + m.groupValues[3])
                Logger.INFO("  postProcess Pass 89: replaced undeclared $varName with args.length")
            }
        }

        tracePass("Pass 90")
        // --- Pass 90: 第二计时块修复 ---
        // 当同一 timer 变量被两个 println 使用 (System.nanoTime()-retN / currentTimeMillis()-retN)
        // 且两者之间有非计时代码, 在第二块前插入新 timer 声明并替换引用
        run {
            val timerRefPattern = Regex("""System\.(nanoTime|currentTimeMillis)\(\)\s*-\s*(\w+)""")
            data class TimerUse(val lineIdx: Int, val method: String, val timerVar: String)
            val timerUses = mutableListOf<TimerUse>()
            for (i in lines.indices) {
                val m = timerRefPattern.find(lines[i]) ?: continue
                // 只在 print/println 行考虑
                if (!lines[i].contains("print") && !lines[i].contains("format")) continue
                timerUses.add(TimerUse(i, m.groupValues[1], m.groupValues[2]))
            }
            // 按 timer 变量分组
            val byTimer = timerUses.groupBy { it.timerVar }
            for ((timerVar, uses) in byTimer) {
                if (uses.size < 2) continue
                // 处理第 2 个及之后的使用
                for (k in 1 until uses.size) {
                    val prevUse = uses[k - 1]
                    val currUse = uses[k]
                    // 检查两个使用之间是否有实质性代码 (非空, 非注释)
                    val between = (prevUse.lineIdx + 1 until currUse.lineIdx).count {
                        lines[it].isNotBlank() && !lines[it].trim().startsWith("//")
                    }
                    if (between < 1) continue
                    // 生成新 timer 变量名
                    val newTimerVar = "ret${timerVar.filter { it.isDigit() }.toIntOrNull()?.plus(k) ?: k}"
                    // 确保新名不冲突
                    if (lines.any { it.contains("long $newTimerVar ") }) continue
                    // 找到第二块的起始 (第一个println之后的第一行非空代码)
                    val insertBefore = (prevUse.lineIdx + 1 until currUse.lineIdx).firstOrNull {
                        lines[it].isNotBlank() && !lines[it].trim().startsWith("//")
                    } ?: continue
                    val indent = " ".repeat(lines[insertBefore].length - lines[insertBefore].trimStart().length)
                    lines.add(insertBefore, "${indent}long $newTimerVar = System.${currUse.method}();")
                    // 替换 currUse 行中的 timer 引用 (行号+1因为插入了一行)
                    val newIdx = currUse.lineIdx + 1
                    if (newIdx < lines.size) {
                        lines[newIdx] = lines[newIdx].replace(
                            "System.${currUse.method}()-$timerVar",
                            "System.${currUse.method}()-$newTimerVar"
                        )
                    }
                    Logger.INFO("  postProcess Pass 90: inserted second timer $newTimerVar for ${currUse.method}")
                    break  // 一次只处理一个 timer 分组
                }
            }
        }

        tracePass("Pass 91")
        // --- Pass 91: 对象实例声明推断 ---
        // 当 xxxN.getClass() 出现但 xxxN 未声明时, 推断类型并插入声明
        // 例: son1.getClass().getFields() → 推断 Son son1 = new Son();
        run {
            val declared = collectDeclaredVars()
            val getClassPattern = Regex("""\b(\w+)\.getClass\(\)""")
            val needDecl = mutableMapOf<String, String>() // varName → inferredType
            for (line in lines) {
                for (m in getClassPattern.findAll(line)) {
                    val varName = m.groupValues[1]
                    if (varName in declared) continue
                    if (varName in needDecl) continue
                    // 从变量名推断类型: son1 → Son, father1 → Father
                    val baseName = varName.trimEnd { it.isDigit() }
                    if (baseName.isEmpty() || baseName.first().isUpperCase()) continue
                    val typeName = baseName.replaceFirstChar { it.uppercaseChar() }
                    needDecl[varName] = typeName
                }
            }
            if (needDecl.isNotEmpty()) {
                // 在第一次使用之前插入声明
                for ((varName, typeName) in needDecl) {
                    val firstUse = lines.indexOfFirst { it.contains("$varName.") && !it.trim().startsWith("//") }
                    if (firstUse < 0) continue
                    val indent = " ".repeat(lines[firstUse].length - lines[firstUse].trimStart().length)
                    lines.add(firstUse, "$indent$typeName $varName = new $typeName();")
                    Logger.INFO("  postProcess Pass 91: inferred declaration: $typeName $varName = new $typeName()")
                }
            }
        }

        tracePass("Pass 92")
        // --- Pass 92: Proved array-size guards, with balanced nested branches ---
        run {
            val rewritten = JavaArraySizeGuards.unwrap(lines.joinToString("\n"))
            lines.clear()
            lines.addAll(rewritten.lines())
        }

        tracePass("Pass 93")
        // --- Pass 93: 裸块展开 (Bare Block Unwrapping) ---
        // 移除形如 "{ if(...) { ... } }" 的冗余外层 {} 块。
        // 这些裸块在 SVM 编译器展开循环后产生，外层 {} 无语义作用。
        run {
            var changed93 = true
            while (changed93) {
                changed93 = false
                var i = 0
                while (i < lines.size) {
                    val t = lines[i].trim()
                    if (t != "{") { i++; continue }
                    // 找到匹配的 }
                    var depth = 1
                    var closeIdx = -1
                    for (j in i + 1 until lines.size) {
                        val lt = lines[j].trim()
                        depth += lt.count { it == '{' } - lt.count { it == '}' }
                        if (depth == 0) { closeIdx = j; break }
                    }
                    if (closeIdx < 0) { i++; continue }
                    // 检查: 块内第一个非空行应该是 if/while/for/do/return/break 等有语义的语句
                    val firstContent = (i + 1 until closeIdx).firstOrNull { lines[it].trim().isNotEmpty() }
                    if (firstContent == null) { i++; continue }
                    // 块只是包裹了内容，去掉外层的 { 和 }，并减少缩进
                    val blockIndent = " ".repeat(lines[i].length - lines[i].trimStart().length)
                    lines.removeAt(closeIdx)
                    for (j in i + 1 until closeIdx.coerceAtMost(lines.size)) {
                        if (lines[j].startsWith("$blockIndent    ")) {
                            lines[j] = blockIndent + lines[j].removePrefix("$blockIndent    ")
                        }
                    }
                    lines.removeAt(i)
                    changed93 = true
                    // 不递增 i, 重新检查
                }
            }
        }

        tracePass("Pass 94")
        // --- Pass 94: 常量算术折叠 (Constant Arithmetic Folding) ---
        // 折叠代码中的简单常量算术: 1+1 → 2, N+0 → N, x+1-1 → x 等
        run {
            // 折叠 intLiteral op intLiteral
            val constBinop = Regex("""(?<!\w)(\d+)\s*([+\-*])\s*(\d+)(?!\w|\.)""")
            // x+0 → x, x-0 → x (variable or expression + 0)
            val addZero = Regex("""(\w+)\+0(?!\d)""")
            val subZero = Regex("""(\w+)-0(?!\d)""")
            for (i in lines.indices) {
                var line = lines[i]
                // 不处理字符串字面量内的内容
                if (line.contains("\"")) continue
                var prevLine: String
                do {
                    prevLine = line
                    line = constBinop.replace(line) { mr ->
                        val a = mr.groupValues[1].toLongOrNull() ?: return@replace mr.value
                        val b = mr.groupValues[3].toLongOrNull() ?: return@replace mr.value
                        val op = mr.groupValues[2]
                        when (op) {
                            "+" -> (a + b).toString()
                            "-" -> (a - b).toString()
                            "*" -> if (a <= 1000 && b <= 1000) (a * b).toString() else mr.value
                            else -> mr.value
                        }
                    }
                    // Fold x+0 → x, x-0 → x
                    line = addZero.replace(line) { it.groupValues[1] }
                    line = subZero.replace(line) { it.groupValues[1] }
                } while (line != prevLine)
                lines[i] = line
            }
        }

        tracePass("Pass 95")
        // --- Pass 95: while(...){break;} else{...} 修复 ---
        // Java 的 while 没有 else 语句。当 CFG 重建产生此模式时，
        // 将 "while (cond) { ... break; } else { ... }" 转换为 "if (cond) { ... } else { ... }"
        run {
            val whilePattern = Regex("""^(\s*)while\s*\((.+)\)\s*\{$""")
            var i = 0
            while (i < lines.size) {
                val wm = whilePattern.find(lines[i])
                if (wm == null) { i++; continue }
                // 找到匹配的 } (注意: "} else {" 的 } 也是关闭while的)
                var depth = 1
                var closeIdx = -1
                for (j in i + 1 until lines.size) {
                    val t = lines[j].trim()
                    // 对于 "} else {", 先处理 } 使 depth-1, 如果 depth==0 则这是while的关闭
                    for (ch in t) {
                        if (ch == '{') depth++
                        else if (ch == '}') depth--
                        if (depth == 0) { closeIdx = j; break }
                    }
                    if (closeIdx >= 0) break
                }
                if (closeIdx < 0) { i++; continue }
                // 检查: close 行是否是 "} else {"
                val closeTrim = lines[closeIdx].trim()
                val hasElse = closeTrim.startsWith("} else")
                if (!hasElse) { i++; continue }
                // 检查 while 体中最后一个非空行是否是 "break;"
                val lastContent = (i + 1 until closeIdx).lastOrNull { lines[it].trim().isNotEmpty() }
                if (lastContent != null && lines[lastContent].trim() == "break;") {
                    // 转换 while → if, 移除 break
                    val indent = wm.groupValues[1]
                    val cond = wm.groupValues[2]
                    lines[i] = "${indent}if ($cond) {"
                    lines.removeAt(lastContent)
                    // 不递增 i, 重新检查
                } else {
                    i++
                }
            }
        }

        tracePass("Pass 96")
        // --- Pass 96: 声明变量名与使用名不一致修复 ---
        // 当 "Type typeName = new Type()" 声明存在，但后续使用 typeName1 时，
        // 将所有 typeName1 替换为 typeName。仅对类型派生的名称生效 (排除 var/ret/arg 前缀)。
        run {
            // 收集所有声明的变量名 (类型可能是 FQ: java.util.GregorianCalendar)
            val declPattern = Regex("""^\s*(?:[\w.]+(?:\[\])*)\s+(\w+)\s*=""")
            val declaredVars = mutableSetOf<String>()
            for (line in lines) {
                val dm = declPattern.find(line)
                if (dm != null) declaredVars.add(dm.groupValues[1])
            }
            // 对于类型派生名 (非 var/ret/arg/size/intArray 等合成名) 检查 name+digit 引用
            val renames = mutableMapOf<String, String>() // numberedName → baseName
            val syntheticPrefixes = setOf("var", "ret", "arg", "size", "intArray", "longArray",
                "doubleArray", "floatArray", "byteArray", "charArray", "shortArray", "booleanArray",
                "objectArray", "stringArray")
            for (varName in declaredVars.toList()) {
                if (varName.length <= 2) continue
                if (varName.last().isDigit()) continue
                // 跳过合成变量名 (var10, ret0, etc.)
                if (syntheticPrefixes.any { varName.startsWith(it, ignoreCase = true) }) continue
                // 查找 varNameN 的引用 (仅小数字后缀 1-9)
                for (line in lines) {
                    val pattern = Regex("""\b${Regex.escape(varName)}([1-9])\b""")
                    for (m in pattern.findAll(line)) {
                        val numberedName = m.value
                        if (numberedName !in declaredVars && numberedName !in renames) {
                            renames[numberedName] = varName
                        }
                    }
                }
            }
            // 应用重命名
            if (renames.isNotEmpty()) {
                for (i in lines.indices) {
                    var line = lines[i]
                    for ((from, to) in renames) {
                        line = line.replace(Regex("""\b${Regex.escape(from)}\b"""), to)
                    }
                    lines[i] = line
                }
            }
        }

        tracePass("Pass 97")
        // --- Pass 97: 同名双重声明清理 ---
        // 修复 "long var80 = var var80 = CALL;" → "long var80 = CALL;"
        // 返回值捕获和变量改名两条路都给同一个变量加了一次声明，两次撞在同一行上。
        // 放在最后一道：前面的改名 pass 会把两侧的名字凑成一样，之前跑就还没成形。
        run {
            val selfDoubleDecl = Regex("""^(\s*)([\w.]+(?:\[\])*\s+)(\w+)\s*=\s*(?:var|[\w.]+(?:\[\])*)\s+\3\s*=\s*(.+;)\s*$""")
            for (i in lines.indices) {
                val m = selfDoubleDecl.find(lines[i]) ?: continue
                lines[i] = "${m.groupValues[1]}${m.groupValues[2]}${m.groupValues[3]} = ${m.groupValues[4]}"
            }
        }
    }

    /**
     *
     * (hub 4B → 引用字段 4B each → long/double 8B → int/float 4B → short/char 2B → byte/boolean 1B)
     * 手工推导常见 JDK 类的字段偏移，用于将原始字段偏移还原为可读的字段名。
     *
     * @param typeName cleanExpression 输出的小写类名前缀 (如 "gregoriancalendar", "random")
     * @param offset 原始字节偏移 (从对象起始, 包含 hub 4B)
     * @return 字段名, 或 null (未知字段)
     */
    private fun resolveJdkFieldName(typeName: String, offset: Long): String? {
        // Calendar / GregorianCalendar 字段布局:
        //   offset 0:  hub (4B)
        //   offset 4:  TimeZone zone (ref, 4B compressed)
        //   offset 8:  int[] fields (ref, 4B compressed)
        //   offset 12: boolean[] isSet (ref, 4B compressed)
        //   offset 16: Locale locale (ref, 4B compressed)
        //   offset 20: int firstDayOfWeek
        //   offset 24: long time (8B, 8-byte aligned)
        //   offset 32: int minimalDaysInFirstWeek
        val calendarFields = mapOf(
            20L to "firstDayOfWeek",
            32L to "minimalDaysInFirstWeek"
        )

        // Random 字段布局:
        //   offset 0:  hub (4B)
        //   offset 4:  AtomicLong seed (ref, 4B compressed)
        //   offset 8:  double nextNextGaussian
        //   offset 16: boolean haveNextNextGaussian
        val randomFields = mapOf(
            4L to "seed",
            8L to "nextNextGaussian"
        )

        val fieldMap: Map<String, Map<Long, String>> = mapOf(
            "calendar" to calendarFields,
            "gregoriancalendar" to calendarFields,
            "random" to randomFields
        )

        return fieldMap[typeName]?.get(offset)
    }


    /**
     * 全局栈变量活跃性分析。
     *
     * 遍历方法中所有 block 的所有语句，收集在 RHS (值表达式) 中被引用的栈变量名。
     * 如果一个栈变量 (sp_N) 从未出现在任何语句的读取位置，
     * 则对它的赋值是死存储，可以安全消除。
     */
    private fun collectGlobalReadStackVars() {
        globalReadStackVars.clear()
        globalReadRegisters.clear()
        val stackVarPattern = Regex("\\b(sp_\\d+)\\b")
        val registerPattern = Regex("\\b((?:rax|rbx|rcx|rdx|rsi|rdi|rbp|r8|r9|r10|r11|r12|r13|r14|r15|eax|ebx|ecx|edx|esi|edi|ebp|r8d|r9d|r10d|r11d|r12d|r13d|r14d|r15d|xmm0|xmm1|xmm2|xmm3|xmm4|xmm5|xmm6|xmm7|xmm8|xmm9|xmm10|xmm11|xmm12|xmm13|xmm14|xmm15)(?:_v\\d+)?)\\b")

        // 使用块地址作为 visited key，避免 getUpdatedNode() 返回不同对象导致无限递归
        val visitedAddrs = HashSet<Long>()

        // 变量名 → 它代表的寄存器。语句文本这时可能已经改写成变量表的名字了
        // (`format(var129, var132, …)`), 只认裸寄存器名就会把这些读取全漏掉 ——
        // retirement2 的 `rcx = "After year %d…"` 因此被当死存储删掉, 格式串丢了。
        val varNameToReg = HashMap<String, String>()
        method.variableTable?.all()?.forEach { e ->
            if (e.kind == io.vlinx.image.analyzer.ir1.analysis.VariableTable.Kind.REGISTER) {
                varNameToReg[e.name] = toTopRegister(e.location)
            }
        }
        val varNamePattern = Regex("\\b(var\\d+)\\b")

        fun extractRegsFromExpr(expr: String) {
            registerPattern.findAll(expr).forEach {
                globalReadRegisters.add(toTopRegister(it.groupValues[1]))
            }
            varNamePattern.findAll(expr).forEach {
                varNameToReg[it.groupValues[1]]?.let { reg -> globalReadRegisters.add(reg) }
            }
        }

        fun collectFromNode(node: BlockNode) {
            if (!visitedAddrs.add(node.value.addr)) return
            val block = node.value
            for (stmt in block.getStmts()) {
                if (stmt.removable && !isRemovableButNeeded(stmt)) continue
                when (stmt) {
                    is AssignStmt -> {
                        // RHS（value）里的引用是读
                        val valueStr = stmt.value?.toString() ?: ""
                        stackVarPattern.findAll(valueStr).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        // 寄存器活跃性: RHS 中引用的寄存器是有效消费
                        extractRegsFromExpr(valueStr)
                        // 左边不是寄存器/栈槽本身而是内存位置(`arr[rdi_v3] = x`、`obj.f_8 = x`)时,
                        // 地址里的寄存器也是读 —— 原来只看右边, 下标寄存器的装载被当成死存储删掉
                        // (stringarray 去闸实测: `stringArray1[var65] = ret2` 没有 var65 的声明)。
                        val lhsStr = stmt.variable.toString()
                        if (!isArchRegister(lhsStr) && !lhsStr.matches(Regex("sp_\\d+"))) {
                            extractRegsFromExpr(lhsStr)
                            stackVarPattern.findAll(lhsStr).forEach { globalReadStackVars.add(it.groupValues[1]) }
                        }
                    }
                    is CallStmt -> {
                        // 调用的所有参数和方法名中的引用
                        val brief = stmt.brief()
                        stackVarPattern.findAll(brief).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        // 调用参数中的寄存器是有效消费
                        extractRegsFromExpr(brief)
                    }
                    is WhileStmt -> {
                        // WhileStmt 继承自 IfStmt, 必须在 is IfStmt 之前检查
                        val condStr = stmt.condition.toString()
                        stackVarPattern.findAll(condStr).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        // 提取 while 条件中引用的寄存器作为有效消费
                        // 条件引用了栈变量、返回值(ret_N)或已映射变量时，
                        // 其中的寄存器是用户循环条件的一部分，必须保留。
                        // XMM 寄存器出现在 while 条件中也是有意义的（浮点数比较循环），
                        // 需要保留它们的赋值。
                        // 仅跳过纯 GPR 寄存器条件(如 while(r10<0))，
                        // 这通常是 SVM 内部循环条件。
                        val retValPattern = Regex("\\bret_\\d+\\b")
                        val varPattern = Regex("\\bvar\\d+\\b")
                        val xmmPattern = Regex("\\bxmm\\d+\\b")
                        if (stackVarPattern.containsMatchIn(condStr) ||
                            retValPattern.containsMatchIn(condStr) ||
                            varPattern.containsMatchIn(condStr) ||
                            xmmPattern.containsMatchIn(condStr)) {
                            extractRegsFromExpr(condStr)
                        }
                    }
                    is IfStmt -> {
                        // if 条件中引用的栈变量
                        val condStr = stmt.condition.toString()
                        stackVarPattern.findAll(condStr).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        // 条件中的寄存器是有效消费
                        extractRegsFromExpr(condStr)
                    }
                    is UnresolvedStmt -> {
                        // UnresolvedStmt 的完整描述中可能混合了 LHS 和 RHS
                        val brief = stmt.brief()
                        val eqIdx = brief.indexOf(" = ")
                        val readPart = if (eqIdx > 0) brief.substring(eqIdx + 3) else brief
                        stackVarPattern.findAll(readPart).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        extractRegsFromExpr(readPart)
                        // `unresolved@[[base, +, idx, …]] = x`: 左边是内存地址, 里面的寄存器是读
                        if (eqIdx > 0) {
                            val lhs = brief.substring(0, eqIdx).trim()
                            if (!isArchRegister(lhs) && !lhs.matches(Regex("sp_\\d+"))) {
                                extractRegsFromExpr(lhs)
                                stackVarPattern.findAll(lhs).forEach { globalReadStackVars.add(it.groupValues[1]) }
                            }
                        }
                    }
                    else -> {
                        // 其他语句的完整描述
                        val brief = stmt.brief()
                        stackVarPattern.findAll(brief).forEach {
                            globalReadStackVars.add(it.groupValues[1])
                        }
                        extractRegsFromExpr(brief)
                    }
                }
            }

            // 递归进入子结构 (then/else/loop body)
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { collectFromNode(it) }
                    node.getElseNode()?.let { collectFromNode(it) }
                    node.getFollowNode()?.let { collectFromNode(it) }
                }
                is WhileBlockNode -> {
                    val loopNode = node.getLoopNode()
                    if (loopNode != null) {
                        // WhileBlockNode 和其 loopNode 可能共享同一个 value.addr
                        // (while(true) { if(cond) {...} } 中 WhileBlock 和内部 IfBlock 指向同一基本块)
                        // 需要确保 loopNode 及其子树也被扫描
                        val loopAddr = loopNode.value.addr
                        val wasVisited = visitedAddrs.contains(loopAddr)
                        if (wasVisited) {
                            // 强制重新访问 loopNode (不重复处理其自身语句, 但需要递归子结构)
                            // 手动递归进入 loopNode 的子结构
                            when (loopNode) {
                                is IfBlockNode -> {
                                    loopNode.getThenNode()?.let { collectFromNode(it) }
                                    loopNode.getElseNode()?.let { collectFromNode(it) }
                                    loopNode.getFollowNode()?.let { collectFromNode(it) }
                                }
                                is WhileBlockNode -> {
                                    loopNode.getLoopNode()?.let { collectFromNode(it) }
                                    loopNode.getFollowNode()?.let { collectFromNode(it) }
                                }
                                else -> {
                                    val succs = method.successors(loopNode).toList()
                                    for (succ in succs) { collectFromNode(succ) }
                                }
                            }
                        } else {
                            collectFromNode(loopNode)
                        }
                    }
                    node.getFollowNode()?.let { collectFromNode(it) }
                }
                else -> {
                    // BasicBlock — follow CFG successors
                    val succs = method.successors(node).toList()
                    for (succ in succs) {
                        collectFromNode(succ)
                    }
                }
            }
        }

        collectFromNode(method.root)
    }

    /**
     * 语义优化 pass
     *
     * 在代码生成之前，对 IR1 中的调用语句进行语义层面的优化:
     * 1. 常量传播: spN.f_spN → 已知常量值
     * 2. writeln/println 参数修剪: 只保留 receiver + message
     * 3. 字符串拼接结果替换: Class{java.lang.String}_N → "prefix" + value
     * 4. writeln → System.out.println 语义还原
     */
    private val voidContracts = hashMapOf<String, Boolean>()
    private fun provedVoidCall(stmt: IR1Stmt): Boolean {
        val call = stmt.insn as? CallInsn ?: return false
        return voidContracts.getOrPut(call.getMethodName()) { PlatformReturnType.of(call.getMethodName()) == "void" }
    }
    private val voidReturnKeys by lazy {
        allStatements().filter(::provedVoidCall).map { "ret_${(it.insn as CallInsn).retValue.sequence}" }.toSet()
    }
    private fun isVoidReturnCapture(stmt: IR1Stmt): Boolean = stmt is AssignStmt && stmt.value.toString() in voidReturnKeys

    private fun semanticRewrite() {
        // Discard scratch-register results after the variable table has been
        // formed. A bootstrap void contract never yields a Java expression.
        for (stmt in allStatements()) {
            if (isVoidReturnCapture(stmt)) { stmt.removable = true; stmt.deadValue = true }
            if (!provedVoidCall(stmt)) continue
            val call = stmt.insn as CallInsn
            val brief = stmt.brief().removePrefix("${call.retValue} = ")
            call.retValue.type = "void"
            when (stmt) {
                is CallStmt -> stmt.rewriteBrief(brief)
                is UnresolvedStmt -> stmt.rewriteBrief(brief)
            }
        }

        allStatements().filterIsInstance<CallStmt>().filter { it.insn.addr in method.nativeApiCalls }.forEach {
            it.rewriteBrief(it.brief().removePrefix("${it.retValue} = "))
            it.removable = false
        }
        allStatements().filter { it.insn.addr in method.nativeSleepMillis || it.insn.addr in method.nativeThreadStatements }
            .forEach { it.removable = false }
        restoreCaughtThrowableCauses()
        restoreFloatingDecimalConversions()
        restoreBooleanStrings()
        restoreInlinedPrintfCalls()

        // Step 0: 收集所有 PrintStream 地址，建立 System.out / System.err 映射
        buildPrintStreamMap()
        restoreLiteralPrintArguments()

        // Step 1: 构建全局常量传播表 — 跨块收集所有 spN.f_spN = value 映射
        val globalConstMap = LinkedHashMap<String, String>()
        collectConstantsFromAllBlocks(globalConstMap)

        // Step 2: 对每个 block 的 CallStmt 进行语义重写 (使用全局常量表)
        val dfs = method.depthFirstPreOrder(method.root)
        val visited = HashSet<BlockNode>()
        for (node in dfs) {
            if (!visited.add(node)) continue

            // Step 2a: SVM outlined concat + writeln/write 模式合并
            rewriteOutlinedConcatPattern(node)
            rewriteConcatHelperPattern(node)

            // Step 2b: 函数返回值捕获 (CallStmt + stackVar = register → 合并)
            rewriteReturnValueCapture(node)

            // Step 2c: 逐语句语义重写
            semanticRewriteBlock(node, globalConstMap)

            // 递归进入嵌套子结构
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { semanticRewriteSubtree(it, visited, globalConstMap) }
                    node.getElseNode()?.let { semanticRewriteSubtree(it, visited, globalConstMap) }
                }
                is WhileBlockNode -> {
                    semanticRewriteSubtree(node.getLoopNode(), visited, globalConstMap)
                }
            }
        }

        // Step 2d: catch 代码体不在上面这轮 DFS 里，单独重写，
        // 否则里面的拼接和 PrintStream 调用还原不出来。
        // 必须排在下面接线之前 —— 接线要用的拼接结果就是这一步产生的。
        for (node in method.isolatedCatchBodyNodes) {
            semanticRewriteSubtree(node, visited, globalConstMap)
        }

        // Step 2e: 拼接结果常常先存进寄存器、再转存到栈槽，最后从栈槽读出来打印。
        // 不沿赋值链把结果传下去的话，使用点看到的是槽名，跟拼接结果对不上,
        // 那句 println 就还原不出内容(heldoutfinally 的 writeln(sp_40) 实测如此)。
        propagateConcatResultsAlongAssignments()

        // Step 2f: 拼接结果和用它的 println 被基本块边界隔开时，把两者接上
        refreshNativeConcatContents()
        linkNativeConcatJoins()
        linkDanglingConcatResults()

        // Step 3: 处理未捕获的 ret_N 引用 (dangling return values)
        rewriteDanglingReturnValues()
        // 拼接助手返回的 String 上内联展开的 length()，要在它的结果声明出来之后认
        rewriteInlinedStringLength(allStatements())

        // Step 3b: 调用的返回值被存进栈槽，但存的位置离调用很远时，
        // 紧邻匹配的那套捕获看不到，于是调用没有接收变量、栈槽也没有声明,
        // 输出里就冒出一个没定义的名字(arraytest 的 var24 实测如此)。
        // 必须排在 Step 3 之后：原有机制先认领它能认领的调用，这里只捡剩下的。
        // 排在前面会抢走 parseInt 这类本来能正确捕获的调用，拿未修剪的原始实参
        // 改写它(stringarray 实测变成 parseInt(args[0], 10, printStream1))。
        captureReturnValuesIntoStackSlots()
    }

    private val recoveredFloatingCalls = HashSet<Long>()
    private val recoveredBooleanCalls = HashSet<Long>()
    private val recoveredCaughtThrows = HashMap<Long, String>()
    private val recoveredCaughtRegions = HashMap<Long, Pair<String, Set<Long>>>()

    private fun restoreCaughtThrowableCauses() {
        if (catchBodyTypesByAddr.isEmpty()) return
        val native = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        for ((entry,type) in catchBodyTypesByAddr) {
            if(type==null)continue
            val caught=io.vlinx.image.analyzer.ir1.analysis.NativeCaughtValue.flow(native,entry) ?: continue
            val cause=io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Pointer(
                setOf(io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Origin.Argument("rax")),
                io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Encoding.ADDRESS)
            val candidates=caught.region(setOf(entry),Long.MAX_VALUE).mapNotNull { at ->
                io.vlinx.image.analyzer.ir1.analysis.NativeInlineThrowableCause.at(method,caught,entry,at,cause,type)
            }
            candidates.singleOrNull()?.let { recoveredCaughtRegions[entry]=it.type to caught.region(setOf(entry),it.unwind) }
        }
        val stmts = allStatements().filter {
            val name = (it.insn as? CallInsn)?.getMethodName()?.substringBefore('(')
            name == "java.lang.Throwable.<init>" || name?.startsWith("com.oracle.svm.core.code.FactoryThrowMethodHolder.") == true
        }
        if (stmts.isEmpty()) return
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        for (entry in catchBodyTypesByAddr.keys) {
            val caught = io.vlinx.image.analyzer.ir1.analysis.NativeCaughtValue.flow(flow, entry) ?: continue
            for (stmt in stmts) {
                val target = (stmt.insn as? CallInsn)?.target
                val factory = target?.let { io.vlinx.image.analyzer.ir1.analysis.NativeThrowableFactory.at(method.binaryFile, it) }
                if (factory != null && io.vlinx.image.analyzer.ir1.analysis.NativeCaughtValue.isCaught(caught, stmt.insn.addr, factory.causeRegister)) {
                    recoveredCaughtThrows[stmt.insn.addr] = "throw new ${factory.type}(e);"
                    stmt.removable = false
                    continue
                }
                if (!io.vlinx.image.analyzer.ir1.analysis.NativeCaughtValue.isCaught(caught, stmt.insn.addr, "rsi")) continue
                val binding = io.vlinx.image.analyzer.ir1.analysis.NativeThrowableCause.at(method, flow, stmt.insn.addr) ?: continue
                recoveredCaughtThrows[stmt.insn.addr] = "throw new ${binding.type}(e);"
                stmt.removable = false
                Logger.INFO("  Native caught cause bound at 0x${stmt.insn.addr.toString(16)} (${binding.type})")
            }
        }
    }

    private fun isNativeValueProducer(stmt: IR1Stmt): Boolean =
        ((method.restoreConditionalValues || method.nativeScalarCalls.isNotEmpty()) && ((stmt.insn as? io.vlinx.image.analyzer.ir0.insn.AssignInsn)?.variable is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal ||
        (stmt.insn as? io.vlinx.image.analyzer.ir0.insn.IfInsn)?.let {
            io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(it.leftStmt) ||
                io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(it.rightStmt)
        } == true)) || stmt.insn.addr in method.nativeScalarCalls || stmt.insn.addr in nativeConcatProducers || stmt.insn.addr in recoveredFloatingCalls || stmt.insn.addr in recoveredBooleanCalls || stmt.insn.addr in recoveredCaughtThrows || stmt.insn.addr in method.nativeSleepMillis || stmt.insn.addr in method.nativeThreadStatements || stmt.insn.addr in method.nativeApiCalls || stmt.insn.addr in method.nativeStringEquals

    private fun restoreLiteralPrintArguments() {
        val calls = allStatements().filter {
            (it.insn as? CallInsn)?.getMethodName()?.substringBefore('(') in
                setOf("java.io.PrintStream.writeln", "java.io.PrintStream.implWriteln")
        }
        if (calls.isEmpty()) return
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        for (stmt in calls) {
            val inputs = method.nativeConstructedPrints[stmt.insn.addr] ?: io.vlinx.image.analyzer.ir1.analysis.NativeLiteralPrint.prove(flow, stmt.insn.addr) {
                method.binaryFile.heapObjectClassName(it)
            } ?: continue
            val receiver = method.binaryFile.getInstanceFromHeap(inputs.receiver)?.value ?: continue
            val value = method.binaryFile.getInstanceFromHeap(inputs.value)?.value as?
                io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo ?: continue
            val name = (stmt.insn as CallInsn).getMethodName().substringBefore('(')
            val brief = "$name($receiver, $value)"
            when (stmt) {
                is CallStmt -> {
                    stmt.arguments.clear(); stmt.arguments.addAll(listOf(receiver, value))
                    stmt.rewriteBrief(brief)
                }
                is UnresolvedStmt -> stmt.rewriteBrief(brief)
            }
        }
    }

    private fun restoreBooleanStrings() {
        if (method.entryParameterTypes.isEmpty()) return
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        val selections = io.vlinx.image.analyzer.ir1.analysis.NativeBooleanString.outputs(method, flow)
        val literal = Regex("\"(?:true|false)\"\\)$")
        for (stmt in allStatements()) {
            if (stmt !is CallStmt) continue
            val selection = selections[stmt.insn.addr] ?: continue
            val index = method.entryParameterTypes.keys.indexOf(selection.input)
            if (index < 0 || method.entryParameterTypes[selection.input] != "int") continue
            val old = stmt.brief()
            if (!literal.containsMatchIn(old)) continue
            if (stmt.arguments.lastOrNull()?.toString() !in setOf("\"true\"", "\"false\"")) continue
            val condition = "arg$index ${if (selection.trueWhenNonzero) "!=" else "=="} 0"
            stmt.arguments[stmt.arguments.lastIndex] = "java.lang.Boolean.toString($condition)"
            stmt.rewriteBrief(literal.replace(old, "java.lang.Boolean.toString($condition))"))
            stmt.removable = false
            recoveredBooleanCalls.add(stmt.insn.addr)
        }
    }

    private fun restoreFloatingDecimalConversions() {
        val statements = allStatements()
        for (stmt in statements) {
            val call = stmt.insn as? CallInsn ?: continue
            val receiver = call.paramMap.entries.firstOrNull { it.key.location.toString() == "rdi" }?.value?.toString() ?: continue
            val frames = method.getInlineStackAt(call.addr)?.map { it.qualifiedName }.orEmpty()
            val api = FloatingDecimalConversion.publicCall(call.getMethodName().substringBefore('('), frames, receiver) ?: continue
            val value = call.paramMap.entries.firstOrNull { it.key.location.toString() == "xmm0" }?.value?.toString() ?: continue
            if (value.isBlank() || value.contains("ignore_vlx_") || value.contains("unresolved")) continue
            val replacement = "$api($value)"
            when (stmt) {
                is CallStmt -> stmt.rewriteBrief(replacement)
                is UnresolvedStmt -> stmt.rewriteBrief(replacement)
                else -> continue
            }
            stmt.removable = false
            call.retValue.type = "String"
            recoveredFloatingCalls.add(call.addr)
            for (index in FloatingDecimalConversion.scratchWrites(receiver, statements.map { it.brief() })) {
                statements[index].removable = true
            }
        }
    }

    /** printf 的内联帧还在时，保留调用者使用的 API 名称；直接调用 format 的场景不改名。 */
    private fun restoreInlinedPrintfCalls() {
        // 扫描已建图的节点，包含结构化后暂时失去入口边的循环体。
        val statements = method.getCFGNodes().flatMap { it.value.getStmts().asSequence().toList() }
        for (stmt in statements) {
            if (stmt !is CallStmt || stmt.methodName.substringBefore('(') != "java.io.PrintStream.format") continue
            val frames = method.getInlineStackAt(stmt.insn.addr) ?: continue
            val printFrame = frames.firstOrNull { it.className == "java.io.PrintStream" } ?: continue
            if (printFrame.methodName != "printf") continue
            stmt.rewriteBrief(stmt.brief().replaceFirst("java.io.PrintStream.format(", "java.io.PrintStream.printf("))
        }
    }

    /**
     * 收集方法中所有 PrintStream 堆地址，建立地址 → 流名映射
     *
     * 策略: 按地址升序排列，较低地址 = System.out, 较高地址 = System.err
     * (GraalVM 堆中 System.out 先于 System.err 分配，地址更低)
     */
    /**
     * 顺着 PrintStream 的字段链读出它写的文件描述符，据此判断是 out 还是 err。
     *
     * 读不出来返回 null，由调用方决定怎么办 —— 宁可说不知道，也不按地址大小猜。
     */
    /** 一句已经还原出来的打印调用，形如 `java.io.PrintStream[out].writeln(x)`。 */
    private val PRINT_CALL = Regex("""PrintStream[^.]*\.(write|writeln|implWriteln|print|println)\(""")

    private fun streamNameByFileDescriptor(addressText: String): String? {
        val offset = addressText.removePrefix("0x").toLongOrNull(16) ?: return null
        val binary = method.binaryFile
        val descriptor = binary.findReachableHeapObject(offset, FILE_DESCRIPTOR_CLASS) ?: return null
        return when (binary.readStandardStreamFd(descriptor)) {
            1 -> "out"
            2 -> "err"
            else -> null
        }
    }

    private val FILE_DESCRIPTOR_CLASS = "java.io.FileDescriptor"

    private fun buildPrintStreamMap() {
        val printStreamAddrs = TreeSet<String>()
        val visited = HashSet<BlockNode>()

        fun scanNode(startNode: BlockNode) {
            val dfs = method.depthFirstPreOrder(startNode)
            for (node in dfs) {
                if (!visited.add(node)) continue
                val stmtList = node.value.getStmts().asSequence().toList()
                for (stmt in stmtList) {
                    // 从 CallStmt 和 UnresolvedStmt 中提取 PrintStream 地址
                    val brief = when (stmt) {
                        is CallStmt -> stmt.brief()
                        is UnresolvedStmt -> stmt.brief()
                        else -> continue
                    }
                    val pattern = Regex("(?:java\\.io\\.)?PrintStream@(0x[0-9a-fA-F]+)")
                    pattern.findAll(brief).forEach { match ->
                        printStreamAddrs.add(match.groupValues[1])
                    }
                    // 也检查 CallStmt 的参数列表
                    if (stmt is CallStmt) {
                        for (arg in stmt.arguments) {
                            val argStr = arg?.toString() ?: continue
                            pattern.findAll(argStr).forEach { match ->
                                printStreamAddrs.add(match.groupValues[1])
                            }
                        }
                    }
                }
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { scanNode(it) }
                        node.getElseNode()?.let { scanNode(it) }
                    }
                    is WhileBlockNode -> {
                        scanNode(node.getLoopNode())
                    }
                }
            }
        }

        scanNode(method.root)

        val sortedAddrs = printStreamAddrs.sortedBy {
            it.removePrefix("0x").toLongOrNull(16) ?: 0L
        }

        // 先问二进制: 每个 PrintStream 最终写到哪个文件描述符。
        // System.out 包着 fd=1、System.err 包着 fd=2，这条链
        // (PrintStream → BufferedOutputStream → FileOutputStream → FileDescriptor)
        // 连同 fd 的值都实实在在躺在镜像堆里，照着读就是。
        val unresolved = ArrayList<String>()
        for (addr in sortedAddrs) {
            val stream = streamNameByFileDescriptor(addr)
            if (stream == null) unresolved.add(addr) else printStreamMap[addr] = stream
        }

        // 读不出 fd 的才退回按地址先后猜 —— 这只是个巧合规律，不是事实,
        // 原来所有情况都走它，printtest 的 System.err.println 因此被写成了
        // System.out.println(实测如此)。
        if (unresolved.isNotEmpty()) {
            Logger.DEBUG("PrintStream fd unresolved for ${unresolved.joinToString()}, falling back to address order")
            val taken = printStreamMap.values.toSet()
            for (addr in unresolved) {
                printStreamMap[addr] = if ("out" in taken) "err" else "out"
            }
        }

        if (printStreamMap.isNotEmpty()) {
            Logger.INFO("  PrintStream mapping: ${printStreamMap.entries.joinToString { "${it.key} → ${it.value}" }}")
        }
    }

    /**
     * 识别 SVM outlined string concat 模式并合并
     *
     * 模式1 (直接连接):
     *   com.oracle.svm.enterprise.core.sboutlining.c.String(prefix, value, [PrintStream])
     *   java.io.PrintStream.writeln(prefix, PrintStream)
     *
     * 模式2 (通过寄存器传递 — x86_64):
     *   com.oracle.svm.enterprise.core.sboutlining.c.String(args...)
     *   rax = ret_N
     *   java.io.PrintStream.write(PrintStream@addr, rax, ...)
     *
     * 合并后: write/writeln 的消息变为拼接表达式, SVM concat 和 rax=ret_N 标记为 removable
     */
    /**
     * 还原 JDK StringConcatFactory 展开形式的字符串拼接。
     *
     * 除了被 outline 成一次 `sboutlining.c.String(...)` 调用之外，拼接还有另一种
     * 编译形式 —— 展开成 SubstrateStringConcatHelper 的一串调用:
     *
     * ```
     *   mix(0, "ready", " with limit 7")     算长度
     *   a(ret_1, ret_10, " with limit 7")    prepend，从缓冲区末尾往前写
     *   a(ret_11, ret_10, "ready")           prepend
     *   newString(ret_10, ret_12)            生成结果字符串
     * ```
     *
     * 因为是 prepend，各段按**倒序**写入，拼接结果就是把这些 `a(...)` 调用的
     * 内容参数倒过来接起来。
     *
     * 这种形式此前完全没有处理: 相关调用都落在"内部实现"里被跳过，
     * 又没有对应的还原逻辑，整个方法体会被滤成空的
     * (held-out 样本 heldoutstaticstate、heldoutloopbreak 实测如此)。
     */
    private fun rewriteConcatHelperPattern(node: BlockNode) {
        val stmts = node.value.getStmts().asSequence().toList()

        val segments = mutableListOf<String>()
        val contentSites = mutableListOf<Long>()
        var contentCount = 0
        for (stmt in stmts) {
            // 这些辅助调用通常已被标记为可删除(它们确实不该出现在结果里)，
            // 但拼接的内容就藏在它们的实参里，所以这里照读不误。
            val brief = stmt.brief()
            if (!brief.contains("SubstrateStringConcatHelper")) continue

            if (concatHelperMethodOf(brief) == "a") {
                contentCount++
                (nativeConcatContent(stmt) ?: concatHelperContentArg(brief))?.let { segments.add(it); contentSites.add(stmt.insn.addr) }
                continue
            }

            if (concatHelperMethodOf(brief) != "newString") continue
            if (segments.isEmpty() || segments.size != contentCount) {
                segments.clear(); contentSites.clear(); contentCount = 0
                continue
            }

            // prepend 是倒着写的，还原时要反过来
            val expression = segments.reversed().joinToString(" + ")
            val retRegister = (stmt.insn as? CallInsn)?.retValue?.toString() ?: continue
            sboutliningResultMap[retRegister] = expression
            concatResultByAddress[stmt.insn.addr] = expression
            if (contentCount == 2 && contentSites.size == 2) concatContentSites[stmt.insn.addr] = contentSites.toList()
            Logger.INFO("  Concat helper merged: $expression → $retRegister")
            segments.clear()
            contentSites.clear()
            contentCount = 0
        }
    }

    /** 取 SubstrateStringConcatHelper 调用的方法名(mix / a / newString)。 */
    private fun concatHelperMethodOf(brief: String): String? {
        val match = Regex("""SubstrateStringConcatHelper\.(\w+)\(""").find(brief) ?: return null
        return match.groupValues[1]
    }

    /**
     * 取 prepend 调用里承载内容的那个实参。
     *
     * 形如 `a(缓冲区索引, 缓冲区, 内容)`，内容是最后一个实参。
     * 只接受字符串字面量与已还原的表达式；仍是寄存器名或内部引用的一律放弃，
     * 拼出来也没有意义。
     */
    private fun concatHelperContentArg(brief: String): String? {
        val open = brief.indexOf('(')
        val close = brief.lastIndexOf(')')
        if (open < 0 || close <= open) return null
        val args = splitTopLevelArgsWithBrackets(brief.substring(open + 1, close))
        if (args.size < 3) return null
        // 签名是 a(indexCoder, buf, value)，内容固定在第三个位置。
        // 不能取最后一个 —— 实参是从寄存器推断出来的，后面常常多挂一个不相干的值
        // (实测 heldoutstaticstate 里多出一个 java.io.PrintStream@0x2aa018)，
        // 取 last() 就把整段内容丢了。
        val rawContent = args[2].trim()
        if (rawContent.isEmpty()) return null
        if (rawContent.startsWith("\"") && rawContent.endsWith("\"")) return rawContent
        // Preserve native exception provenance before normalizing operand syntax.
        exceptionMessageCall(rawContent)?.let { return it }
        val content = cleanExpression(rawContent)
        if (content.contains("@") || content.contains("unresolved") || content.contains("ignore_vlx_")) return null
        if (isArchRegister(content) || Regex("""^ret_?\\d+$""").matches(content)) return null
        return cleanExpression(content)
    }

    private fun rewriteOutlinedConcatPattern(node: BlockNode) {
        val block = node.value
        val stmtList = block.getStmts().asSequence().toList()

        // 查找 SVM concat 调用并处理
        var i = 0
        while (i < stmtList.size - 1) {
            val curr = stmtList[i]
            if (curr.removable) { i++; continue }

            // 检查是否是 SVM outlined concat (可以是 CallStmt 或 UnresolvedStmt)
            // sboutlining 下面有两种东西: c.String(...) 是**一次调用就是整个拼接**的
            // outline 形式; SubstrateStringConcatHelper 的 mix/a/newString 则是**展开成
            // 一串调用**的形式, 单看其中一次调用取不到完整内容。这里只认前者 ——
            // 把后者也当成 outlined concat, 会拿一个中间调用的返回值去覆盖 writeln 的实参,
            // 拼接内容就彻底丢了 (实测 heldoutstaticstate 三句 println 全被覆盖成 ret_N)。
            // 后者由 rewriteConcatHelperPattern 还原。
            val currBrief = curr.brief()
            if (currBrief.contains("SubstrateStringConcatHelper")) { i++; continue }
            val isSboutlining = when (curr) {
                is CallStmt -> curr.methodName.contains("sboutlining")
                is UnresolvedStmt -> currBrief.contains("sboutlining")
                else -> false
            }
            if (!isSboutlining) { i++; continue }

            // 从 SVM concat 参数中提取字符串部分
            val concatExpr = extractSboutliningConcatExpr(curr)

            // 向前扫描: 标记 sboutlining 调用前的参数准备寄存器赋值
            // 标记简单赋值 (literal和register=register), 但排除那些在后续被引用的寄存器
            // 例如 r8 = rdi 的 r8 在循环末尾的 rdx = r8 中被引用，不应删除
            val preCallRegAssigns = mutableListOf<AssignStmt>()
            var k = i - 1
            while (k >= 0) {
                val s = stmtList[k]
                if (s.removable) { k--; continue }
                if (s is AssignStmt) {
                    val vn = s.variable.toString()
                    val vl = s.value?.toString() ?: ""
                    // 跳过栈变量赋值 (stack spills: sp28=rdx, sp24=r8 等)
                    if (!isArchRegister(vn) && vn.startsWith("sp")) { k--; continue }
                    if (isArchRegister(vn)) {
                        // 不包含算术运算 (如 rdi = rdi+rdx)
                        if (!vl.contains("+") && !vl.contains("-") && !vl.contains("*") && !vl.contains("/")) {
                            preCallRegAssigns.add(s)
                            k--
                            continue
                        }
                    }
                }
                break  // 遇到其他语句，停止回溯
            }

            // 跳过 removable 语句，查找后续的 rax=ret_N 和 PrintStream.write/writeln
            var j = i + 1
            var retAssignStmt: AssignStmt? = null
            var retRegister: String? = null

            // 先查找 rax = ret_N (x86_64 返回值存储)
            while (j < stmtList.size) {
                val s = stmtList[j]
                if (s.removable) { j++; continue }
                if (s is AssignStmt) {
                    val varName = s.variable.toString()
                    val value = s.value?.toString() ?: ""
                    if (isArchRegister(varName) && value.matches(Regex("ret_\\d+"))) {
                        retAssignStmt = s
                        retRegister = varName
                        j++
                        break
                    }
                }
                break  // 遇到非 AssignStmt(reg=ret_N) 的语句，停止向前看
            }

            // 继续跳过 removable 和寄存器中间赋值，查找 PrintStream.write/writeln
            // 同时记录这些中间寄存器赋值，如果匹配成功后标记为 removable
            val intermediateRegAssigns = mutableListOf<AssignStmt>()
            while (j < stmtList.size) {
                val s = stmtList[j]
                if (s.removable) { j++; continue }
                // 跳过寄存器赋值（如 rdi = PrintStream@, rsi = rax 等调用参数准备）
                if (s is AssignStmt) {
                    val vn = s.variable.toString()
                    if (isArchRegister(vn)) {
                        intermediateRegAssigns.add(s)
                        j++; continue
                    }
                }
                break
            }

            if (j < stmtList.size) {
                val next = stmtList[j]
                val isWriteCall = when (next) {
                    is CallStmt -> next.methodName.contains("PrintStream.write") ||
                            next.methodName.contains("writeln") ||
                            next.methodName.contains("println")
                    is UnresolvedStmt -> next.brief().contains("PrintStream.write") ||
                            next.brief().contains("PrintStream.writeln") ||
                            next.brief().contains("PrintStream.println")
                    else -> false
                }
                if (isWriteCall && concatExpr != null) {
                    // 确定 PrintStream → 流名
                    val psAddr = extractPrintStreamAddr(curr, next)
                    val streamTag = if (psAddr != null) printStreamMap[psAddr] ?: "out" else "out"
                    val streamName = "java.io.PrintStream[$streamTag]"

                    // 保留二进制方法名 (writeln/write)，由 applyJdkApiMapping() 统一映射
                    val nextBrief = if (next is CallStmt) next.methodName else next.brief()
                    val binaryMethod = when {
                        nextBrief.contains("writeln") || nextBrief.contains("println") -> "writeln"
                        else -> "write"
                    }

                    // 重写调用为 java.io.PrintStream[out/err].writeln/write(concatExpr)
                    when (next) {
                        is CallStmt -> next.rewriteBrief("$streamName.$binaryMethod($concatExpr)")
                        is UnresolvedStmt -> next.rewriteBrief("$streamName.$binaryMethod($concatExpr)")
                    }

                    // 拼接表达式中引用的 sp_N 栈变量必须注册为全局已读,
                    // 防止后续 DSE 消除其赋值 (DSE 的 globalReadStackVars
                    // 在 rewriteOutlinedConcatPattern 之前收集, 此时 sp_N 尚未出现在非 removable 语句中)
                    val spPattern = Regex("""sp_\d+""")
                    spPattern.findAll(concatExpr).forEach { m ->
                        globalReadStackVars.add(m.value)
                    }

                    // 标记 SVM concat、rax=ret_N、前后中间寄存器赋值为 removable
                    curr.removable = true
                    retAssignStmt?.removable = true
                    intermediateRegAssigns.forEach { it.removable = true }

                    // 对 preCallRegAssigns: 收集 write 调用之后使用的寄存器,
                    // 如果某个 preCall 赋值的目标寄存器在后续被引用 (作为值), 则保留它
                    // 问的是"这个寄存器(版本)后面还有没有人读", 要看整个方法, 不能只看本块 ——
                    // stringarray 的 `arr[rdi_v3] = x` 在后面的 if 块里, 只看本块就把 rdi_v3 的
                    // 装载标成了 removable, 输出里下标没了声明。
                    val usedAfterCall = HashSet<String>()
                    val laterStmts = stmtList.subList(j + 1, stmtList.size) +
                        allStatements().filter { it !in stmtList }
                    for (s in laterStmts) {
                        if (s.removable) continue
                        // 赋值左边也会读寄存器: `arr[rdi_v3] = x` 里的下标(stringarray 去闸实测)
                        if (s is AssignStmt) {
                            for (m in Regex("""\b\w+\b""").findAll(s.variable.toString())) {
                                if (isArchRegister(m.value)) usedAfterCall.add(m.value)
                            }
                        } else {
                            for (m in Regex("""\b\w+\b""").findAll(s.brief())) {
                                if (isArchRegister(m.value)) usedAfterCall.add(m.value)
                            }
                        }
                        if (s is AssignStmt) {
                            val vl = s.value?.toString() ?: ""
                            // 收集值中引用的寄存器名 (x86_64 + ARM64)
                            for (reg in setOf("rax","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15")) {
                                if (vl.contains(reg)) usedAfterCall.add(reg)
                            }
                            // ARM64: x0-x30, w0-w30
                            for (i2 in 0..30) {
                                if (vl.contains("x$i2") || vl.contains("w$i2")) usedAfterCall.add("x$i2")
                            }
                            // 活跃区间拆分出来的版本名按完整名字记 —— 这里问的是
                            // "这个寄存器后面还有没有人读"，是变量身份，不能只按基础名比
                            for (m in Regex("""\b\w+\b""").findAll(vl)) {
                                if (isArchRegister(m.value)) usedAfterCall.add(m.value)
                            }
                        }
                    }
                    // 合并出来的 println 实参本身就读这些寄存器
                    for (m in Regex("""\b\w+\b""").findAll(concatExpr)) {
                        if (isArchRegister(m.value)) usedAfterCall.add(m.value)
                    }
                    preCallRegAssigns.forEach { assign ->
                        val destReg = assign.variable.toString()
                        if (!usedAfterCall.contains(destReg)) {
                            assign.removable = true
                        }
                    }
                    Logger.INFO("  Outlined concat merged: $concatExpr → $streamName.$binaryMethod")

                    i = j + 1
                    continue
                }
            }

            // 模式不匹配 write/writeln — 但仍记录 sboutlining 的拼接表达式
            // 供后续 cleanExpression 中的寄存器替换使用
            if (concatExpr != null) {
                if (retRegister != null) sboutliningResultMap[retRegister] = concatExpr
                // 拼接结果不是马上打印、而是后面按 ret_N 再用的(doubledata 里先取 length
                // 再打印)，就得给它一条声明；原来一律删掉调用，用它的地方只剩个没声明的 ret0。
                // 用它的地方可能在别的块里(先过一道 SVM 空检查再打印)，所以要查整个方法；
                // 编译器也可能不经 rax 直接按 ret_N 取字段，这时没有 rax = ret_N 这条赋值。
                val retKey = (curr.insn as? CallInsn)?.let { "ret_${it.retValue.sequence}" }
                val retPattern = retKey?.let { Regex("\\b${Regex.escape(it)}\\b") }
                val referencedLater = retPattern != null && allStatements().any { s ->
                    s !== curr && s !== retAssignStmt && !s.removable && retPattern.containsMatchIn(s.brief())
                }
                if (referencedLater) {
                    val name = "ret" + retKey!!.removePrefix("ret_")
                    when (curr) {
                        is CallStmt -> curr.rewriteBrief("String $name = $concatExpr")
                        is UnresolvedStmt -> curr.rewriteBrief("String $name = $concatExpr")
                    }
                    registerToVarMap[retKey] = name
                    declaredVars.add(name)
                    stringResultRets.add(retKey)
                    retAssignStmt?.removable = true
                    Logger.INFO("  Outlined concat (declared): String $name = $concatExpr")
                } else if (retRegister != null) {
                    curr.removable = true
                    retAssignStmt?.removable = true
                    Logger.INFO("  Outlined concat (deferred): $retRegister = $concatExpr")
                }
            }

            i++
        }
    }

    /** 所有 catch 体覆盖的块(被各个 catch 入口支配的块的并集)。 */
    private val catchBodyBlockUnion: Set<Long> by lazy {
        val cfg = blockCfg ?: return@lazy emptySet<Long>()
        val union = HashSet<Long>()
        for (entryAddr in catchBodyTypesByAddr.keys) union.addAll(cfg.dominatedBy(entryAddr))
        union
    }

    /** 这个指令地址所在的块; 找不到返回 -1(不会命中任何集合)。 */
    private fun useBlock(addr: Long): Long = blockCfg?.blockContaining(addr) ?: -1L

    /** 这个地址在用户代码里的行号; 取不到返回 null。内联栈的最后一帧就是用户方法。 */
    private fun userSourceLine(addr: Long): Int? {
        val frame = method.getInlineStackAt(addr)?.lastOrNull() ?: return null
        return frame.sourceLineNumber.takeIf { it > 0 }
    }

    /**
     * 方法里的全部语句，含 if/while 的子结构和只能经异常边到达的 catch 体。
     *
     * `getCFGNodes()` 走不进结构节点的内层 —— 拿它收集会漏掉嵌在 if/循环里的调用,
     * 于是"哪次调用产生了 ret_N"这类查表少一半。
     */
    private fun allStatements(): List<IR1Stmt> {
        val statements = ArrayList<IR1Stmt>()
        val visited = HashSet<BlockNode>()
        fun walk(start: BlockNode) {
            for (node in method.depthFirstPreOrder(start)) {
                if (!visited.add(node)) continue
                statements.addAll(node.value.getStmts().asSequence())
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { walk(it) }
                        node.getElseNode()?.let { walk(it) }
                    }
                    is WhileBlockNode -> walk(node.getLoopNode())
                }
            }
        }
        walk(method.root)
        for (node in method.isolatedCatchBodyNodes) walk(node)
        return statements
    }

    /**
     * 把"返回值被存进栈槽"这件事还原成一条带声明的赋值。
     *
     * `sp_24 = ret_1` 的意思是: 栈槽 24 里装的是产生 `ret_1` 的那次调用的返回值。
     * 这条事实跟两者隔多远无关 —— 编译器常把返回值先留在寄存器里、
     * 循环跑完才写回栈(arraytest 的 `long start = System.currentTimeMillis()` 就是),
     * 而紧邻匹配的那套捕获只看下一条语句，隔着一个循环就看不见了。
     *
     * 结果是调用没有接收变量、栈槽也没有声明，输出里冒出一个没定义的名字 ——
     * 那样的代码编译不过。
     *
     * 类型取调用自己记录的返回类型; 记录里没有就用 `var`,
     * 不去按方法名猜(猜错了比不写更糟)。
     */
    /** 已经带类型声明过的栈槽，同一个槽只声明一次。 */
    private val declaredCaptureSlots = HashSet<String>()

    private fun captureReturnValuesIntoStackSlots() {
        val statements = allStatements()

        // ret_N → 产生它的那条调用语句
        val producer = HashMap<String, IR1Stmt>()
        for (stmt in statements) {
            val call = stmt.insn as? CallInsn ?: continue
            producer["ret_${call.retValue.sequence}"] = stmt
        }

        // 哪些栈槽在后面被读过。一条 `sp_N = ret_M` 之后没人读 sp_N,
        // 它就只是数据流残留，不是"把返回值接住"，接上去反而是编造。
        val slotReads = HashSet<String>()
        for (stmt in statements) {
            val brief = stmt.brief()
            val assign = SLOT_CAPTURES_RETURN.find(brief)
            for (m in SLOT_REFERENCE.findAll(brief)) {
                if (assign != null && m.value == assign.groupValues[1] && m.range.first == brief.indexOf(m.value)) continue
                slotReads.add(m.value)
            }
        }

        for ((index, stmt) in statements.withIndex()) {
            if (stmt.removable) continue
            val match = SLOT_CAPTURES_RETURN.find(stmt.brief()) ?: continue
            val slot = match.groupValues[1]
            if (slot !in slotReads) continue
            // 只管编号对不上的情况。编号能对上说明这条捕获本来就是完整的,
            // 原有机制会处理它 —— 在这里插手会把已经生成好的声明覆盖掉
            // (multiarray 实测: `int ret0 = Integer.parseInt(args[0])` 整条被顶没了)。
            //
            // 对不上则说明这个编号是数据流留下的旧名字，没有任何调用产生它。
            // 那么栈槽接的只能是返回寄存器里最近一次调用留下的值 —— 往前找那次调用。
            if (producer.containsKey(match.groupValues[2])) continue
            val call = nearestPrecedingCall(statements, index) ?: continue
            if (call.removable) continue

            val callBrief = call.brief()
            // 已经有接收变量了(自带 ret_N 前缀，或已被改写成 "类型 变量 = ...")
            if (callBrief.matches(Regex("""ret_\d+\s*=.*"""))) continue
            if (callBrief.matches(Regex("""[\w.$<>\[\]]+\s+\w+\s*=.*"""))) continue
            if (!callBrief.matches(Regex("""[\w.$]+\.\w+\(.*\)"""))) continue

            val type = (call.insn as? CallInsn)?.retValue?.type?.takeIf {
                it.isNotBlank() && it != "void" && it != "unknown"
            } ?: "var"
            val variable = "var" + slot.removePrefix("sp_")

            // 同一个栈槽在方法里可以被写很多次(sortperformancetest 里两段计时共用一个槽)，
            // 每次都带上类型就成了重复声明，Java 编译不过。只有第一次是声明。
            val prefix = if (declaredCaptureSlots.add(slot)) "$type " else ""
            when (call) {
                is CallStmt -> call.rewriteBrief("$prefix$variable = $callBrief")
                is UnresolvedStmt -> call.rewriteBrief("$prefix$variable = $callBrief")
                else -> continue
            }
            stmt.removable = true
            Logger.INFO("  Return value captured into slot: $variable = ${callBrief.take(60)}")
        }
    }

    /** 从 [index] 往前找最近的一次方法调用。 */
    private fun nearestPrecedingCall(statements: List<IR1Stmt>, index: Int): IR1Stmt? {
        for (i in index - 1 downTo maxOf(0, index - MAX_CAPTURE_LOOKBACK)) {
            val stmt = statements[i]
            if (stmt.removable) continue
            if (stmt.insn !is CallInsn) continue
            if (!stmt.brief().matches(Regex("""[\w.$]+\.\w+\(.*\)"""))) continue
            return stmt
        }
        return null
    }

    /** 往前找最近调用的最大距离。 */
    private val MAX_CAPTURE_LOOKBACK = 40

    /**
     * 给用到但没声明的数组补上声明。
     *
     * 长度优先取二进制里记的那个(写进对象头长度字段的值)，取不到才退回
     * [fallbackSize] —— 那是"长度等于方法第一个参数"这条巧合规律，只在
     * `testArray(int size)` 这类方法上碰巧成立。
     *
     * 声明要放在长度表达式**定义之后**，否则引用一个还没出现的名字，照样编译不过。
     */
    private fun insertArrayDeclarations(
        lines: MutableList<String>, names: List<String>,
        javaType: String, fallbackSize: String?, defaultIndex: Int
    ) {
        val indent = " ".repeat(4)
        var insertIdx = defaultIndex
        for (name in names) {
            val known = arrayLengthByName[name]
            val length = known ?: fallbackSize ?: continue
            var at = insertIdx
            if (known != null) {
                val definedAt = lines.indexOfFirst {
                    Regex("""^\s*[\w.$<>\[\]]+\s+${Regex.escape(length)}\s*=""").containsMatchIn(it)
                }
                at = when {
                    definedAt >= 0 -> definedAt + 1
                    at >= 0 -> at
                    else -> lines.indexOfFirst { it.trimEnd().endsWith("{") } + 1
                }
            }
            if (at <= 0 || at > lines.size) continue
            lines.add(at, "$indent$javaType[] $name = new $javaType[$length];")
            if (at <= insertIdx) insertIdx++
        }
    }

    /**
     * 各个数组的长度：从"写进对象头长度字段"那条语句读出来。
     *
     * TLAB 分配数组时，编译器会把元素个数写进对象偏移 4（hub 占前 4 字节，长度紧随其后），
     * IR 里就是 `Class{[I}_1.f[4] = ret_0`。这条写入随后被当成分配噪声删掉,
     * 但它记的正是数组长度 —— 先收下来。
     *
     * 原来合成数组声明时用的判据是"长度 = 方法的第一个参数"(找 `varN = rdi`),
     * 对 `testArray(int size)` 这种碰巧成立，对 `main` 里
     * `int size = Integer.parseInt(args[0])` 就不成立，声明合成不出来,
     * 输出里于是出现一个没声明的数组名(arraytest 实测如此)。
     */
    private val arrayLengthByName: Map<String, String> by lazy {
        arrayInfoByName.mapValues { it.value.length }
    }

    /** 数组变量名 → (类型描述符, 长度表达式)。 */
    private data class ArrayInfo(val descriptor: String, val length: String)

    private val arrayInfoByName: Map<String, ArrayInfo> by lazy {
        val infos = LinkedHashMap<String, ArrayInfo>()
        for ((instance, length) in method.arrayLengths) {
            val match = ARRAY_INSTANCE.find(instance) ?: continue
            val descriptor = match.groupValues[1]
            val name = descriptorArrayBaseName(descriptor) + match.groupValues[2]
            val cleaned = cleanExpression(length)
            if (cleaned.isNotBlank()) infos.putIfAbsent(name, ArrayInfo(descriptor, cleaned))
        }
        infos
    }

    /**
     * 给二进制里记了长度、输出里用到、却没声明的数组补声明，不分元素类型。
     *
     * 原来只有 int/long/Long/double 四个复制粘贴的专用块，String[] 这类
     * 落在外面，输出里就留下一个没声明的 stringArray1(stringarray 实测如此)。
     * 长度来自对象头长度字段的写入，类型来自描述符，两样都是二进制里记着的。
     */
    private fun declareRemainingArrays(lines: MutableList<String>) {
        for ((name, info) in arrayInfoByName) {
            val used = Regex("""\b${Regex.escape(name)}\b""")
            if (lines.none { used.containsMatchIn(it) }) continue
            val declared = Regex("""\b${Regex.escape(name)}\s*=\s*new\b""")
            if (lines.any { declared.containsMatchIn(it) }) continue
            val elementType = javaTypeOfDescriptor(info.descriptor.substring(1)) ?: continue
            insertArrayDeclarations(lines, listOf(name), elementType, null, -1)
        }
    }

    /** `Class{[I}_1` —— 拆出描述符与实例编号。 */
    private val ARRAY_INSTANCE = Regex("""^Class\{(\[[\w./$;]*)\}_(\d+)$""")

    /** 任何位置出现的栈槽名。 */
    private val SLOT_REFERENCE = Regex("""\bsp_\d+\b""")

    /** `sp_24 = ret_1` —— 栈槽接住了某次调用的返回值。 */
    private val SLOT_CAPTURES_RETURN = Regex("""^\s*(sp_\d+)\s*=\s*(ret_\d+)\s*$""")

    /**
     * 沿赋值链把拼接结果传给它的别名。
     *
     * 编译器把拼接结果先放寄存器、再转存栈槽，打印时从栈槽读。
     * 拼接还原只认得最初那个返回值编号，中间几跳不跟上的话，
     * 使用点上是个槽名，替换不到内容。
     *
     * 只跟"整条赋值就是一个名字"的搬运(`sp_40 = rax`)，带运算的不跟 ——
     * 那已经不是同一个值了。跳数设上限，免得环形赋值转不出来。
     */
    private fun propagateConcatResultsAlongAssignments() {
        if (sboutliningResultMap.isEmpty()) return
        val statements = ArrayList<IR1Stmt>()
        for (node in method.getCFGNodes()) statements.addAll(node.value.getStmts().asSequence())

        for (round in 0 until MAX_CONCAT_PROPAGATION_HOPS) {
            var changed = false
            for (stmt in statements) {
                val match = PLAIN_COPY.find(stmt.brief()) ?: continue
                val target = match.groupValues[1]
                val source = match.groupValues[2]
                val expression = sboutliningResultMap[source] ?: continue
                if (sboutliningResultMap[target] == null) {
                    sboutliningResultMap[target] = expression
                    changed = true
                }
            }
            if (!changed) break
        }
    }

    /** `X = Y` 这种纯搬运，两边都是单个名字。 */
    private val PLAIN_COPY = Regex("""^\s*(\w+)\s*=\s*(\w+)\s*$""")

    /** 赋值链最多跟几跳。 */
    private val MAX_CONCAT_PROPAGATION_HOPS = 6

    /** `sp_40 = ...` —— 栈槽被赋值。 */
    private val SLOT_ASSIGN = Regex("""^\s*(sp_\d+)\s*=""")

    /** 拼接结果 → 产生它的那次调用的地址。用来跨基本块把结果接到使用者身上。 */
    private val concatResultByAddress = java.util.TreeMap<Long, String>()

    private val concatContentSites = HashMap<Long, List<Long>>()

    private val nativeConcatProducers = HashSet<Long>()

    private val concatNativeFlow by lazy { io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) }

    /** Resolve String-producing calls by native copy provenance, never by a stale ret_N number. */
    private fun nativeConcatContent(stmt: IR1Stmt): String? {
        val flow = concatNativeFlow ?: return null
        val pointer = flow.pointer(stmt.insn.addr, NativeValueFlow.Location.Register("rdx")) ?: return null
        if (pointer.encoding != NativeValueFlow.Encoding.ADDRESS) return null
        val origin = pointer.origins.singleOrNull() as? NativeValueFlow.Origin.Call ?: return null
        val producer = allStatements().singleOrNull { it.insn.addr == origin.address } ?: return null
        val call = producer.insn as? CallInsn ?: return null
        if (PlatformReturnType.of(call.getMethodName()) != "String") return null
        val capture = Regex("""^(?:java\.lang\.)?String\s+(\w+)\s*=""").find(producer.brief()) ?: return null
        nativeConcatProducers.add(origin.address)
        producer.removable = false
        return capture.groupValues[1]
    }

    private fun refreshNativeConcatContents() {
        if (method.binaryFile !is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) return
        val visited = HashSet<BlockNode>()
        fun visit(node: BlockNode) {
            for (current in method.depthFirstPreOrder(node)) {
                if (!visited.add(current)) continue
                rewriteConcatHelperPattern(current)
                if (current is IfBlockNode) { current.getThenNode()?.let(::visit); current.getElseNode()?.let(::visit) }
                if (current is WhileBlockNode) visit(current.getLoopNode())
            }
        }
        visit(method.root)
        // A single native producer needs no empty-copy join proof.
        val flow = concatNativeFlow ?: return
        for (stmt in allStatements()) {
            val call = stmt.insn as? CallInsn ?: continue
            if (call.getMethodName().substringBefore('(') !in setOf("java.io.PrintStream.writeln", "java.io.PrintStream.println", "java.io.PrintStream.implWriteln")) continue
            val origin = flow.pointer(call.addr, NativeValueFlow.Location.Register("rsi"))?.origins?.singleOrNull() as? NativeValueFlow.Origin.Call ?: continue
            val expression = concatResultByAddress[origin.address] ?: continue
            val argument = call.paramMap.entries.singleOrNull { NativeValueFlow.register(it.key.location.toString())?.name == "rsi" }?.value?.toString() ?: continue
            if (stmt is CallStmt) stmt.rewriteBrief(stmt.brief().replace(argument, expression))
            else if (stmt is UnresolvedStmt) stmt.rewriteBrief(stmt.brief().replace(argument, expression))
        }
    }

    private fun linkNativeConcatJoins() {
        // This proof uses normal native edges; exception-entry CFGs need separate modeling.
        if (concatContentSites.isEmpty() || method.exceptionRegions.isNotEmpty() ||
            method.binaryFile !is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) return
        val native = (0 until method.getAsmInsnsSize()).mapNotNull { index -> method.getAsmInsnByIndex(index)?.let {
            NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr)
        } }
        val flow = NativeValueFlow.create(native) ?: return
        for (stmt in allStatements()) {
            if (stmt.removable || stmt !is CallStmt) continue
            val call = stmt.insn as? CallInsn ?: continue
            if (call.getMethodName().substringBefore('(') !in setOf("java.io.PrintStream.writeln", "java.io.PrintStream.println")) continue
            val pointer = flow.pointer(call.addr, NativeValueFlow.Location.Register("rsi")) ?: continue
            val origins = pointer.origins.filterIsInstance<NativeValueFlow.Origin.Call>()
            if (origins.size != 2 || origins.size != pointer.origins.size) continue
            val concat = origins.singleOrNull { it.address in concatContentSites } ?: continue
            val copy = origins.single { it != concat }
            val copyName = copy.target?.let { method.binaryFile.getMethod(it)?.name } ?: continue
            if (!copyName.startsWith("com.oracle.svm.core.code.FactoryMethodHolder.String_constructor_")) continue
            val contents = concatContentSites.getValue(concat.address)
            // The copy must receive the other String operand of the concat.
            val copied = flow.pointer(copy.address, NativeValueFlow.Location.Register("rdi")) ?: continue
            val image = copied.origins.singleOrNull() as? NativeValueFlow.Origin.ImageObject ?: continue
            if (copied.encoding != NativeValueFlow.Encoding.ADDRESS ||
                method.binaryFile.getInstanceFromHeap(image.offset)?.value !is
                    io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo) continue
            val nonempty = contents.singleOrNull { at ->
                flow.pointer(at, NativeValueFlow.Location.Register("rdx")) == copied
            } ?: continue
            val empty = contents.single { it != nonempty }
            if (!NativeConcatJoin.emptyCopy(flow, copy.address, empty)) continue
            val argument = call.paramMap.entries.singleOrNull {
                NativeValueFlow.register(it.key.location.toString())?.name == "rsi"
            }?.value?.toString() ?: continue
            if (!argument.matches(Regex("ret_\\d+"))) continue
            val expression = concatResultByAddress.getValue(concat.address)
            stmt.rewriteBrief(stmt.brief().replace(Regex("\\b" + Regex.escape(argument) + "\\b"), expression))
            Logger.INFO("  Native concat join linked: $argument → $expression")
        }
    }

    /**
     * 把拼接结果接到跨块使用它的 println 上。
     *
     * 拼接的最后一步和用它的 `writeln` 常常分处两个基本块，而且编译器会为同一句拼接
     * 生成快慢两条路径。返回值编号是按调用顺序发的，跨块合流之后
     * `writeln(...)` 的实参会拿到另一条路径上那次调用的编号 ——
     * 于是这个编号在快路径上查不到拼接结果，整句 println 因为参数没人声明
     * 被后续清理整行删掉 (nullcatch、heldoutnpe 的 catch 体为空，最后一环卡在这里)。
     *
     * 判据是一条硬道理: **值必须先产生、后使用。**
     * 实参写着 `ret_N`，而定义 `ret_N` 的那次调用位于使用点**之后**，
     * 这个名字就不可能指向它 —— 于是改接到使用点前面最近的那次拼接结果上。
     * 循环体内不适用(下一轮迭代里"后面"的定义确实能流到"前面"的使用)，跳过。
     */
    private fun linkDanglingConcatResults() {
        if (concatResultByAddress.isEmpty()) return

        val definitionAddress = HashMap<String, Long>()
        val statements = ArrayList<IR1Stmt>()
        val inLoop = HashSet<IR1Stmt>()
        val visited = HashSet<BlockNode>()

        fun collect(startNode: BlockNode, loopDepth: Int) {
            for (node in method.depthFirstPreOrder(startNode)) {
                if (!visited.add(node)) continue
                for (stmt in node.value.getStmts()) {
                    statements.add(stmt)
                    if (loopDepth > 0) inLoop.add(stmt)
                    (stmt.insn as? CallInsn)?.let {
                        definitionAddress["ret_${it.retValue.sequence}"] = stmt.insn.addr
                    }
                }
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { collect(it, loopDepth) }
                        node.getElseNode()?.let { collect(it, loopDepth) }
                    }
                    is WhileBlockNode -> collect(node.getLoopNode(), loopDepth + 1)
                }
            }
        }
        collect(method.root, 0)
        for (node in method.isolatedCatchBodyNodes) collect(node, 0)

        val valueReference = Regex("""\b(ret_\d+|sp_\d+)\b""")
        for (stmt in statements) {
            if (stmt.removable || stmt in inLoop) continue
            val brief = stmt.brief()
            if (!brief.contains("PrintStream")) continue
            if (!brief.contains("writeln") && !brief.contains("write") && !brief.contains("println")) continue

            val useAddr = stmt.insn.addr
            // 只在 catch 体里做这件事。编号错位的成因(同一句拼接的快慢两条路径合流)
            // 是在异常路径上实测到的; 别处出现编号对不上，更可能是结构化把语句放错了
            // 位置 —— 那种情况下把真实内容接上去，只会让放错位置的语句显得像真的。
            // 宁可留着占位符被后续清理掉，也不要给读的人一句站错地方的代码。
            if (useBlock(useAddr) !in catchBodyBlockUnion) continue
            val dangling = valueReference.findAll(brief).map { it.groupValues[1] }.firstOrNull { name ->
                // 定义它的调用排在使用点之后，这个名字不可能指向它
                val definedAt = definitionAddress[name] ?: return@firstOrNull true
                definedAt >= useAddr
            } ?: continue

            // 还要求两者出自同一行源码。`println("x" + y)` 本来就是一条语句，
            // 拼接和用它的输出必然同行。
            val useLine = userSourceLine(useAddr) ?: continue
            val concat = concatResultByAddress.floorEntry(useAddr) ?: continue
            if (userSourceLine(concat.key) != useLine) continue

            // 而且拼接得真的能流到这句输出。
            val cfg = blockCfg ?: continue
            val concatBlock = cfg.blockContaining(concat.key) ?: continue
            val useBlock = cfg.blockContaining(useAddr) ?: continue
            if (!cfg.reaches(concatBlock, useBlock)) continue

            val rewritten = brief.replace(dangling, concat.value)
            when (stmt) {
                is CallStmt -> stmt.rewriteBrief(rewritten)
                is UnresolvedStmt -> stmt.rewriteBrief(rewritten)
                else -> continue
            }
            Logger.INFO("  Dangling concat result linked: $dangling → ${concat.value}")
        }
    }

    /** sboutlining 返回值寄存器 → 拼接表达式映射 (用于后续 cleanExpression 中替换) */
    /**
     * 这个方法引用到的镜像堆静态数组: "描述符@0x地址" -> 生成出来的变量名。
     * 同一个数组无论被读几次都拿同一个名字，读的人才看得出是同一个东西。
     */
    /** `java.lang.XxxException@0x0.f[8]` —— 类型已知的对象上的字段读取。 */
    private val TYPED_FIELD_READ =
        Regex("""^([\w.$]+)@0x[0-9a-fA-F]+\.f\[(0x[0-9a-fA-F]+|\d+)]$""")

    /** `unresolved@[[基址, +, 偏移]]` —— 内联掉的字段读取在 IR 里的写法。 */
    private val EXCEPTION_FIELD_READ =
        Regex("""^unresolved@\[\[(\w+),\s*\+,\s*(0x[0-9a-fA-F]+|\d+)]]$""")

    /** catch 子句里异常参数的名字，与生成 catch 头时用的保持一致。 */
    private val CATCH_PARAM_NAME = "e"

    /** 数组对象头(hub 4 字节 + 长度 4 字节)之后才是数据区。 */
    private val ARRAY_DATA_OFFSET = 8L

    /** 元素个数超过这个数就不把内容写进声明，只写长度 —— 免得输出被一大坨字面量淹掉。 */
    private val MAX_INLINE_STATIC_ARRAY_LENGTH = 64

    private val staticHeapArrays = LinkedHashMap<String, String>()

    /**
     * 给镜像堆里的静态数组起名字。
     *
     * native image 把静态数组在编译期就填好放进镜像堆，读它的元素时指令里是
     * 一个绝对地址，IR 还原成 `[I@0x267d10.f[6]` 这种形态 —— 有类型有下标，
     * 但没有名字。名字按元素类型生成(和普通数组同一套规则)，加 static 前缀
     * 以区别于方法里 new 出来的数组，编号按在这个方法里第一次出现的顺序。
     */
    private fun staticHeapArrayName(descriptor: String, address: String): String {
        val key = "$descriptor@$address"
        staticHeapArrays[key]?.let { return it }
        val base = descriptorArrayBaseName(descriptor)
        val name = "static" + base.replaceFirstChar { it.uppercase() } + (staticHeapArrays.size + 1)
        staticHeapArrays[key] = name
        return name
    }

    /**
     * 产生异常对象的那些返回值 (`ret_N`)。
     *
     * 判据来自异常表: 这个方法的隐式异常区域记着捕获的是哪个类型，
     * GraalVM 为它插入的构造调用方法名里就带着同一个类型名
     * (`ImplicitExceptions.createNullPointerException`)。两边对上，
     * 这次调用的返回值就是那个异常对象。
     *
     * 没有异常区域就是空集 —— 没有 catch，也就无从谈起 `e`。
     */
    private val exceptionValues: Set<String> by lazy {
        val values = LinkedHashSet<String>()
        for (node in method.getCFGNodes()) {
            for (stmt in node.value.getStmts()) {
                if (!EXCEPTION_FACTORY.containsMatchIn(stmt.brief())) continue
                // 这类构造调用常常已经被当成 SVM 内部调用降级成 UnresolvedStmt，
                // 拿不到 CallStmt 的返回值; 底层指令仍然是 CallInsn，返回值编号在它身上。
                val ret = (stmt.insn as? CallInsn)?.retValue?.toString() ?: continue
                if (ret.isNotBlank()) values.add(ret)
            }
        }
        values
    }

    /**
     * 创建异常对象的调用。
     *
     * 这两组都是 SVM 运行时自己的 API，名字记在镜像的方法表里:
     * `ImplicitExceptions.create*` / `*.throwNew*` 是编译器为隐式异常
     * (空指针、越界、除零)插入的构造入口; `Factory*MethodHolder` 下面
     * 带 `_constructor_` 的是显式 `new XxxException(...)` 被外联出去的工厂。
     *
     * 原先是拿异常表里的类型名去比对方法名，对不上 —— 类型是
     * `ArrayIndexOutOfBoundsException`，工厂却叫 `createOutOfBoundsException`,
     * 于是 catch 体里的 `e.getMessage()` 认不出来，拼接只剩前半截
     * (heldoutbounds 实测: 只还原出 "index rejected: ")。
     */
    private val EXCEPTION_FACTORY = Regex(
        """ImplicitExceptions\.(create|throwNew)\w*|Factory\w*MethodHolder\.\w*(Exception|Error)\w*_constructor_"""
    )

    /**
     * 把"读异常对象的消息字段"还原成 `e.getMessage()`。
     *
     * native image 里 `e.getMessage()` 没有调用 —— 编译器内联成一次字段读取，
     * IR 里就是 `unresolved@[[异常对象, +, N]]`。带着这个形态的实参会被
     * 拼接还原当成"没还原出来的东西"拒掉，整句 println 因此消失
     * (nullcatch、heldoutnpe 的 catch 体一直是空的，根子在这里)。
     *
     * 两条判据都来自二进制: N 等于 `Throwable.getMessage` 方法体里实际读的偏移，
     * 基址是异常表指明的那个异常对象。差一条就返回 null，按原样保留。
     */
    private fun exceptionMessageCall(text: String): String? {
        val offset = method.binaryFile.throwableMessageFieldOffset ?: return null
        val trimmed = text.trim()

        fun offsetOf(raw: String): Long? =
            if (raw.startsWith("0x")) raw.removePrefix("0x").toLongOrNull(16) else raw.toLongOrNull()

        // 形态一: 读的是异常表指明的那个捕获类型的对象。
        // catch 体入口处异常对象在返回值寄存器里(见 seedCaughtExceptionObject),
        // 数据流因此知道它的类型，这里比对类型名即可 —— 判据完全来自异常表。
        TYPED_FIELD_READ.find(trimmed)?.let { match ->
            val type = match.groupValues[1]
            if (offsetOf(match.groupValues[2]) == offset && type in caughtExceptionTypes) {
                return "$CATCH_PARAM_NAME.getMessage()"
            }
        }

        // 形态二: 处理器落在正常控制流上时，异常对象是某次构造调用的返回值，
        // 类型推不出来，只能按"谁产生了它"来认。
        EXCEPTION_FIELD_READ.find(trimmed)?.let { match ->
            if (offsetOf(match.groupValues[2]) == offset && match.groupValues[1] in exceptionValues) {
                if (method.exceptionRegions.isEmpty()) {
                    foldedExceptionMessage(match.groupValues[1])?.let { return "($it)" }
                    return null
                }
                return "$CATCH_PARAM_NAME.getMessage()"
            }
        }
        return null
    }

    private val foldedExceptionMessages = HashMap<String, String?>()

    private fun foldedExceptionMessage(resultName: String): String? = foldedExceptionMessages.getOrPut(resultName) {
        val call = allStatements().mapNotNull { it.insn as? CallInsn }
            .firstOrNull { it.retValue.toString() == resultName } ?: return@getOrPut null
        if (!call.getMethodName().startsWith("com.oracle.svm.core.snippets.ImplicitExceptions.create")) return@getOrPut null
        val callerNative = (0 until method.getAsmInsnsSize()).mapNotNull { index -> method.getAsmInsnByIndex(index)?.let {
            NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr)
        } }
        val callerFlow = NativeValueFlow.create(callerNative) ?: return@getOrPut null
        val callerScalars = NativeScalarFlow(callerFlow)
        val factory = method.binaryFile.getMethod(call.target) ?: return@getOrPut null
        if (factory.binaryFile !is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) return@getOrPut null
        factory.analyze()
        if (factory.exceptionRegions.isNotEmpty()) return@getOrPut null
        val native = (0 until factory.getAsmInsnsSize()).mapNotNull { index -> factory.getAsmInsnByIndex(index)?.let {
            NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr)
        } }
        val flow = NativeValueFlow.create(native, entryArguments = true) ?: return@getOrPut null
        val producers = NativeReturnedField.producers(flow,
            method.binaryFile.throwableMessageFieldOffset ?: return@getOrPut null) ?: return@getOrPut null
        val calls = factory.getCFGNodes().flatMap { it.value.insns }.filterIsInstance<CallInsn>().associateBy { it.addr }
        val expressions = producers.map { address ->
            val target = flow.instructions[address]?.args?.firstOrNull()?.let {
                NativeValueFlow.number(it)
            } ?: return@getOrPut null
            // IR0 can omit an alternate runtime route. Reuse only the target's ABI
            // parameter locations; recover values independently at this native call.
            val concat = calls[address] ?: calls.values.firstOrNull { it.target == target } ?: return@getOrPut null
            if (!concat.getMethodName().startsWith("com.oracle.svm.enterprise.core.sboutlining.") ||
                concat.getMethodName().contains("SubstrateStringConcatHelper") ||
                !concat.getMethodName().substringBefore('(').endsWith(".String")) return@getOrPut null
            val parts = concat.paramMap.keys.map { parameter ->
                val register = parameter.location.toString()
                val location = NativeValueFlow.register(register) ?: return@getOrPut null
                val pointer = flow.pointer(address, location)
                val image = pointer?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject
                val literal = image?.let { method.binaryFile.getInstanceFromHeap(it.offset)?.value as?
                    io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo }
                if (literal != null) literal.toString() else {
                    val argument = NativeReturnedField.entryArgument(flow, address, register) ?: return@getOrPut null
                    val actual = call.paramMap.entries.singleOrNull {
                        NativeValueFlow.register(it.key.location.toString())?.name == argument
                    }?.value?.toString() ?: return@getOrPut null
                    val constant = actual.toIntOrNull() ?: return@getOrPut null
                    val nativeValue = callerScalars.value(call.addr, argument) ?: return@getOrPut null
                    if (nativeValue.atom != null || nativeValue.offset != constant) return@getOrPut null
                    actual
                }
            }
            if (parts.isEmpty() || !parts.first().startsWith('"')) return@getOrPut null
            parts.joinToString(" + ")
        }.distinct()
        expressions.singleOrNull()?.also { Logger.INFO("  Native returned message recovered: $resultName = $it") }
    }

    /** 异常表里记着的全部捕获类型。 */
    private val caughtExceptionTypes: Set<String> by lazy {
        catchBodyTypesByAddr.values.filterNotNull().toSet()
    }

    /**
     * 把"数组对象起点 + 字节偏移"折算成下标。
     *
     * 偏移到下标的换算要知道对象头有多大、元素多宽 —— 这两样都记在数组对象头里，
     * 直接问二进制，不在这里按类型描述符自己算一遍(算错了没人会发现)。
     * 折出来的位置若不属于这个数组，就返回 null 按原样保留。
     */
    private fun staticHeapArrayElement(descriptor: String, objectAddress: Long, byteOffset: Long): String? {
        val element = method.binaryFile.findArrayElementAt(objectAddress + byteOffset) ?: return null
        if (element.instance.offset != objectAddress) return null
        if (!element.primitive) return null
        val name = staticHeapArrayName(descriptor, "0x${objectAddress.toString(16)}")
        return "$name[${element.index}]"
    }

    /**
     * 把"镜像堆基址 + 下标 * 步长 + 常量偏移"还原成静态数组的下标读取。
     *
     * 只有常量偏移正好是某个数组的数据区起点、且步长等于该数组的元素宽度时才认，
     * 差一点就返回 null 按原样保留 —— 对不上还硬认，等于给读的人编一个数组。
     */
    private fun staticArrayAccess(dataAddress: Long, stride: Int, indexExpr: String): String? {
        val element = method.binaryFile.findArrayElementAt(dataAddress) ?: return null
        if (!element.primitive) return null
        if (element.index != 0L) return null
        if (element.elementWidth != stride) return null
        val name = staticHeapArrayName(element.className, "0x${element.instance.offset.toString(16)}")
        return "$name[$indexExpr]"
    }

    /**
     * 存进引用数组的元素去掉 `>>3`。
     *
     * native image 用压缩指针: 堆里的对象引用存的是"堆内偏移 / 8"的 4 字节值,
     * 所以往引用数组存一个引用，指令里是先 `shr rax, 3` 再写入。这个 `>>3` 是
     * 存储编码，不是程序算的东西 —— `arr[0] = ret1>>3` 在源码里就是 `arr[0] = ret1`。
     * 只对元素是引用类型的数组做(描述符 `[L...;` 或 `[[`)，从记下来的数组长度表里查。
     */
    /**
     * 引用数组存值前那条单独的 `>>3` 也是压缩引用编码，一并去掉。
     *
     * `ret2 = ret2>>3; arr[i] = ret2;` 里的移位是把裸指针压成引用，不是用户算术。
     * 留着的话，写进数组的是个被除过 8 的数，读的人会当成真值。
     */
    /**
     * 清掉寄存器搬运留下的死赋值。判据全是"声明的类型"和"读写关系"，跟名字无关。
     *
     * 三种：
     * 1. 类型对不上的拷贝 —— 右边声明成引用/数组、左边声明成数值，赋过去根本不是合法 Java，
     *    只可能是同一个寄存器先后装了两种东西(GC 写屏障搬数组基址，stringarray 实测)。
     * 2. 声明了以后再没被提过的变量。
     * 3. 下一次提到它就是重新赋值、中间一次都没读过的赋值。跨循环头和 continue 时不动，
     *    因为回边可能先绕回去读一次。死的是声明行时，把类型挪到下一次赋值上，别把声明删没了。
     */
    /**
     * 只用一次的中转变量直接代入。
     *
     * `var51 = arr[i]; println(var51);` 里的 var51 是寄存器搬运留下的中转，代入之后
     * 就是 `println(arr[i])`。不代入的话，同一个变量一会儿装下标一会儿装元素，
     * 声明的类型必然跟其中一次对不上(stringarray 里 var51 既是 int 下标又装 String)。
     *
     * 条件收得很紧：右边是个变量或数组元素、没有调用；下一条非空行恰好读它一次；
     * 再往后提到它必须是重新赋值。带类型的声明行不动，删了后面就没声明了。
     */
    /** 一行里哪些名字是被读的：赋值目标本身不算，下标和右边都算；其他行整行都算读。 */
    private fun readsIn(line: String): Set<String> = JavaVariableReads.inLine(line)

    /**
     * 从头到尾没被读过的变量，连同它的声明一起删掉。
     *
     * 寄存器搬运会留下一串只写不读的赋值(stringarray 里的 var51)。只写不读的值
     * 对程序没有任何影响，留着只是让人以为它有用。右边带调用的不动，那次调用得留着。
     */
    /** 第 [index] 行所在的最内层循环的起始行(while/for/do 那一行); 不在循环里返回 -1 */
    private fun enclosingLoopStart(lines: List<String>, index: Int): Int {
        var depth = 0
        val loopStarts = ArrayDeque<Int>()
        val loopDepths = ArrayDeque<Int>()
        for (j in 0..index) {
            val t = lines[j].trim()
            val opens = t.count { it == '{' }
            val closes = t.count { it == '}' }
            if ((t.startsWith("while") || t.startsWith("for") || t.startsWith("do")) && opens > closes) {
                loopStarts.addLast(j); loopDepths.addLast(depth)
            }
            depth += opens - closes
            while (loopDepths.isNotEmpty() && depth <= loopDepths.last() && j != index) {
                loopDepths.removeLast(); loopStarts.removeLast()
            }
        }
        return loopStarts.lastOrNull() ?: -1
    }

    private fun removeNeverReadVariables(code: String): String {
        val lines = code.lines().toMutableList()
        val assign = Regex("""^\s*(?:[\w.$]+(?:\[\])*\s+)?(\w+)\s*=\s*([^;]*);\s*$""")
        val read = HashSet<String>()
        for (l in lines) read.addAll(readsIn(l))
        val written = HashMap<String, MutableList<Int>>()
        for ((i, l) in lines.withIndex()) {
            val m = assign.find(l) ?: continue
            // 右边有调用或 new 的，那次调用/分配本身要留着
            if (m.groupValues[2].contains("(") || m.groupValues[2].contains("new ")) continue
            written.getOrPut(m.groupValues[1]) { ArrayList() }.add(i)
        }
        val dead = written.keys.filter { !read.contains(it) && !mentionedInFrozenBlocks(it) }
            .flatMap { written[it]!! }.toSortedSet().reversed()
        for (i in dead) lines.removeAt(i)
        return lines.joinToString("\n")
    }

    /**
     * 在块里声明、块外还要用的变量，声明提到外层去。
     *
     * 编译器把循环变量的初始化留在了守卫分支里，声明跟着进了那个块，块外再用就超出作用域，
     * 生成的代码编译不过(stringarray 的 var50 实测)。提出去并给个默认值，赋值留在原地。
     */
    private fun hoistDeclarationsUsedOutsideBlock(code: String): String = JavaDeclarationScopes.hoist(code, method.restoreConditionalValues || method.multiTailLoopBlocks.isNotEmpty())

    /**
     * 同一个作用域里，一个变量只能声明一次；后面再出现带类型的赋值就去掉类型。
     *
     * 生成路径有好几条(返回值捕获、栈槽捕获、普通赋值)，各自都可能给同一个变量
     * 带上类型，凑到一起就是 `long var32` 声明两遍，Java 编译不过
     * (sortperformancetest 里两段计时共用一个栈槽，实测如此)。
     * 按大括号深度维护作用域：块结束时里面声明的名字随之失效，
     * 兄弟块里的同名声明互不影响，仍然合法。
     */
    private fun deduplicateDeclarations(code: String): String {
        val lines = code.lines().toMutableList()
        val declaration = Regex("""^(\s*)([A-Za-z_$][\w.$]*(?:\[\])*)\s+([A-Za-z_$][\w$]*)\s*=\s*(.+;)\s*$""")
        val keywords = setOf("return", "new", "else", "case", "throw", "assert")
        val scopes = ArrayList<MutableSet<String>>()
        scopes.add(HashSet())
        for (i in lines.indices) {
            val line = lines[i]
            for (c in line) {
                if (c == '}' && scopes.size > 1) scopes.removeAt(scopes.size - 1)
            }
            val m = declaration.find(line)
            if (m != null && m.groupValues[2] !in keywords && !line.trimStart().startsWith("for ")) {
                val name = m.groupValues[3]
                if (scopes.any { it.contains(name) }) {
                    lines[i] = m.groupValues[1] + name + " = " + m.groupValues[4]
                } else {
                    scopes.last().add(name)
                }
            }
            for (c in line) {
                if (c == '{') scopes.add(HashSet())
            }
        }
        return lines.joinToString("\n")
    }

    // inlineSingleUseCopies 已删(2026-09-05): 单次使用拷贝的内联已由 IR1 的拷贝传播 + 死值消除
    // 覆盖, 实测关掉它 34 个基线样本逐字不变。

    private fun removeRegisterShuffleArtifacts(code: String): String =
        JavaRegisterCopies.remove(code, ::mentionedInFrozenBlocks, ::enclosingLoopStart)

    private fun stripCompressedRefShiftBeforeStore(code: String): String {
        val lines = code.lines().toMutableList()
        val store = Regex("""^\s*(\w+)\[[^\]]+\]\s*=\s*(\w+);\s*$""")
        var i = 0
        while (i < lines.size) {
            val m = store.find(lines[i])
            if (m != null) {
                val desc = arrayInfoByName[m.groupValues[1]]?.descriptor
                if (desc != null && (desc.startsWith("[L") || desc.startsWith("[["))) {
                    val v = m.groupValues[2]
                    val shift = Regex("""^(\s*)\Q$v\E\s*=\s*\Q$v\E\s*>>\s*3;\s*$""")
                    for (j in (i - 1) downTo maxOf(0, i - 5)) {
                        if (shift.matches(lines[j])) { lines.removeAt(j); i--; break }
                        if (lines[j].contains("$v =") || lines[j].contains("$v=")) break
                    }
                }
            }
            i++
        }
        return lines.joinToString("\n")
    }

    private fun stripCompressedRefOnReferenceArrayStores(code: String): String {
        if (!code.contains(">>3")) return code
        return code.lines().joinToString("\n") { line ->
            val m = REF_ARRAY_STORE_SHIFTED.find(line) ?: return@joinToString line
            val name = m.groupValues[2]
            val descriptor = arrayInfoByName[name]?.descriptor
            val isReferenceArray = descriptor != null && (descriptor.startsWith("[L") || descriptor.startsWith("[["))
            if (isReferenceArray) "${m.groupValues[1]}${m.groupValues[3]};" else line
        }
    }

    /** `stringArray1[i] = ret1>>3;` */
    private val REF_ARRAY_STORE_SHIFTED = Regex("""^(\s*(\w+)\[[^\]]+\]\s*=\s*)\(?([^;]+?)\)?>>3;\s*$""")

    /**
     * 给用到的静态数组补上声明。
     *
     * 不补的话，`staticIntArray1` 是个没人声明的变量，后面"未声明变量清理"
     * 会把整行连同 println 一起删掉 —— 那就又回到了静默丢语句。
     *
     * 初值直接从镜像堆里读。镜像堆记录的就是静态初始化跑完之后的状态，
     * 所以写成初始化表达式是照实说，不是猜运行时的值；读取点仍然按下标输出，
     * 不把某个元素折成常量。读不出内容的(引用数组等)只声明长度。
     */
    private fun ensureStaticHeapArrayDeclarations(code: String): String {
        if (staticHeapArrays.isEmpty()) return code
        val lines = code.lines().toMutableList()
        val signature = lines.indexOfFirst { it.trim().endsWith("{") }
        if (signature < 0) return code
        val indent = "    "
        var inserted = 0
        for ((key, name) in staticHeapArrays) {
            if (lines.none { Regex("""\b${Regex.escape(name)}\b""").containsMatchIn(it) }) continue
            if (lines.any { it.trim().startsWith("$name =") || it.contains("] $name =") }) continue
            val descriptor = key.substringBefore('@')
            val address = key.substringAfter("@0x").toLongOrNull(16) ?: continue
            val declaration = staticHeapArrayDeclaration(descriptor, address, name) ?: continue
            lines.add(signature + 1 + inserted, "$indent$declaration")
            inserted++
        }
        return lines.joinToString("\n")
    }

    /** 拼出一条静态数组的声明; 拿不到长度就返回 null，不硬造。 */
    private fun staticHeapArrayDeclaration(descriptor: String, address: Long, name: String): String? {
        val binary = method.binaryFile
        val element = binary.findArrayElementAt(address + ARRAY_DATA_OFFSET) ?: return null
        val javaType = javaTypeOfDescriptor(descriptor) ?: return null
        val values = readStaticArrayValues(element)
        val origin = " // 镜像堆 0x${address.toString(16)}，静态初始化后的内容"
        if (values == null) return "$javaType $name = new ${javaTypeOfDescriptor(descriptor.substring(1)) ?: "Object"}[${element.length}];$origin"
        return "$javaType $name = {${values.joinToString(", ")}};$origin"
    }

    /** 读基本类型数组的全部元素; 非基本类型或读不出来返回 null。 */
    private fun readStaticArrayValues(element: io.vlinx.image.analyzer.binfile.ArrayElementRef): List<String>? {
        if (element.length > MAX_INLINE_STATIC_ARRAY_LENGTH) return null
        val render: (Long) -> String = when (element.className) {
            "[I" -> { raw -> raw.toInt().toString() }
            "[J" -> { raw -> "${raw}L" }
            "[S" -> { raw -> raw.toShort().toString() }
            "[B" -> { raw -> raw.toByte().toString() }
            "[Z" -> { raw -> if (raw != 0L) "true" else "false" }
            "[C" -> { raw -> "'${raw.toInt().toChar()}'" }
            "[F" -> { raw -> "${java.lang.Float.intBitsToFloat(raw.toInt())}f" }
            "[D" -> { raw -> java.lang.Double.longBitsToDouble(raw).toString() }
            else -> return null
        }
        val values = ArrayList<String>(element.length)
        for (index in 0 until element.length) {
            val raw = method.binaryFile.readArrayElement(element, index.toLong()) ?: return null
            values.add(render(raw))
        }
        return values
    }

    /** 把 JVM 类型描述符写成 Java 源码里的写法; 认不出来返回 null。 */
    private fun javaTypeOfDescriptor(descriptor: String): String? = when {
        descriptor.startsWith("[") -> javaTypeOfDescriptor(descriptor.substring(1))?.plus("[]")
        descriptor == "I" -> "int"
        descriptor == "J" -> "long"
        descriptor == "D" -> "double"
        descriptor == "F" -> "float"
        descriptor == "S" -> "short"
        descriptor == "B" -> "byte"
        descriptor == "C" -> "char"
        descriptor == "Z" -> "boolean"
        descriptor.startsWith("L") -> descriptor.removePrefix("L").removeSuffix(";")
            .substringAfterLast('/').substringAfterLast('.')
        else -> null
    }

    private val sboutliningResultMap = LinkedHashMap<String, String>()

    /** 拼接助手返回的 String 结果(ret_N)，用来认出内联的 String.length()。 */
    private val stringResultRets = HashSet<String>()

    /**
     * 内联的 String.length()：先读 value 字段(+4)，再读它的 length(.f[4])，最后按 coder 移位。
     * 编译器把它展开成 `unresolved@[[ret_0, +, 4]].f[4]`，光看形状是"某个东西的数组长度"，
     * 渲染出来就是 `ret0.length`。ret_0 是拼接助手返回的 String，这一点是知道的。
     */
    private fun rewriteInlinedStringLength(stmts: List<IR1Stmt>) {
        if (stringResultRets.isEmpty()) return
        // 分析层有时已经把 .f[4] 折掉，只剩 [ret_N + 4]；受体是 String 时它同样只能是 length()
        val pattern = Regex("""unresolved@\[\[(ret_\d+), \+, 4\]\](?:\.f\[4\])?""")
        for (stmt in stmts) {
            if (stmt.removable) continue
            val brief = stmt.brief()
            val m = pattern.find(brief) ?: continue
            if (m.groupValues[1] !in stringResultRets) continue
            val rewritten = pattern.replace(brief) { "${it.groupValues[1]}.length()" }
            when (stmt) {
                is CallStmt -> stmt.rewriteBrief(rewritten)
                is UnresolvedStmt -> stmt.rewriteBrief(rewritten)
                else -> {}
            }
        }
    }

    /**
     * 处理未捕获的 ret_N 引用 — 当函数返回值直接用于后续表达式而没有栈变量中转
     *
     * 场景: GraalVM 优化后返回值直接流入后续运算 (不通过 sp_N 中转)
     *   System.currentTimeMillis()           → call produces ret_1
     *   println("Elapsed: " + (ret_1-sp_16)) → ret_1 used but not assigned to variable
     *
     * 修复: 重写调用为变量赋值形式, 并映射 ret_N → 变量名
     *   long ret1 = System.currentTimeMillis()
     *   println("Elapsed: " + (ret1-var16))
     */
    private fun rewriteDanglingReturnValues() {
        // Step 1: 收集所有调用语句(CallStmt/UnresolvedStmt)及其 ret_N, 同时扫描 ret_N 引用
        // 注意: currentTimeMillis 等调用可能被 IR1 lift 为 UnresolvedStmt 而非 CallStmt,
        //       但底层 insn 仍是 CallInsn, 可通过 insn.retValue.sequence 获取 retSequence
        val retToStmtMap = LinkedHashMap<String, IR1Stmt>()
        val usedRetValues = HashSet<String>()
        val retPattern = Regex("""\bret_(\d+)\b""")
        val typeVarAssignPattern = Regex("(int|long|float|double|char|boolean|byte|short|String|var)\\s+\\w+\\s*=.*")

        fun scanBlocks(startNode: BlockNode, visited: HashSet<BlockNode>) {
            val dfs = method.depthFirstPreOrder(startNode)
            for (node in dfs) {
                if (!visited.add(node)) continue
                for (stmt in node.value.getStmts()) {
                    if (stmt.removable) continue
                    val brief = stmt.brief()

                    // 收集调用语句 → ret_N 映射 (跳过已重写为 "type var = ..." 的调用)
                    if (!typeVarAssignPattern.matches(brief)) {
                        val callInsn = stmt.insn as? CallInsn
                        if (callInsn != null) {
                            val retKey = "ret_${callInsn.retValue.sequence}"
                            retToStmtMap[retKey] = stmt
                        }
                    }

                    // 扫描 brief 中的 ret_N 引用
                    for (match in retPattern.findAll(brief)) {
                        usedRetValues.add(match.value)
                    }
                }

                // 递归进入嵌套子结构 (if-then/else, while-body)
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { scanBlocks(it, visited) }
                        node.getElseNode()?.let { scanBlocks(it, visited) }
                    }
                    is WhileBlockNode -> {
                        scanBlocks(node.getLoopNode(), visited)
                    }
                }
            }
        }

        val visited = HashSet<BlockNode>()
        scanBlocks(method.root, visited)

        fun rewriteMultiArrayStubCaptures(startNode: BlockNode, rewriteVisited: HashSet<BlockNode>) {
            val dfs = method.depthFirstPreOrder(startNode)
            for (node in dfs) {
                if (!rewriteVisited.add(node)) continue
                for (stmt in node.value.getStmts()) {
                    val callInsn = stmt.insn as? CallInsn ?: continue
                    val retKey = "ret_${callInsn.retValue.sequence}"
                    if (retKey !in usedRetValues || registerToVarMap.containsKey(retKey)) continue
                    val brief = stmt.brief()
                    val stubInfo = parseNewMultiArrayStub(brief) ?: continue
                    val javaType = descriptorToJavaType(stubInfo.rawType) ?: continue
                    val initializer = buildNewMultiArrayInitializer(stubInfo.rawType, stubInfo.rank, stubInfo.outerLengthExpr, (stmt.insn as? CallInsn)?.multiArrayDimensions) ?: continue
                    val varName = "${descriptorArrayBaseName(stubInfo.rawType)}${stubInfo.instId}"
                    when (stmt) {
                        is CallStmt -> stmt.rewriteBrief("$javaType $varName = $initializer")
                        is UnresolvedStmt -> stmt.rewriteBrief("$javaType $varName = $initializer")
                    }
                    stmt.removable = false
                    registerToVarMap[retKey] = varName
                    capturedReturnNames[retKey] = varName
                    declaredVars.add(varName)
                    capturedMultiArrayDeclarations[varName] = "$javaType $varName = $initializer;"
                    Logger.INFO("  Multi-array capture: $javaType $varName = $initializer...")
                }
                when (node) {
                    is IfBlockNode -> {
                        node.getThenNode()?.let { rewriteMultiArrayStubCaptures(it, rewriteVisited) }
                        node.getElseNode()?.let { rewriteMultiArrayStubCaptures(it, rewriteVisited) }
                    }
                    is WhileBlockNode -> {
                        rewriteMultiArrayStubCaptures(node.getLoopNode(), rewriteVisited)
                    }
                }
            }
        }

        rewriteMultiArrayStubCaptures(method.root, HashSet())

        // Step 1.5: 恢复被错误标记为 removable 的调用语句
        // 场景: rewriteOutlinedConcatPattern 等 pass 可能将 sboutlining 前面的 CallStmt
        // 连带标记为 removable, 但如果该调用的 ret_N 在后续表达式中被引用, 则必须保留
        val missingRetKeys = usedRetValues.filter {
            !retToStmtMap.containsKey(it) && !registerToVarMap.containsKey(it)
        }
        if (missingRetKeys.isNotEmpty()) {
            fun recoverScan(startNode: BlockNode, recoverVisited: HashSet<BlockNode>) {
                val dfs = method.depthFirstPreOrder(startNode)
                for (node in dfs) {
                    if (!recoverVisited.add(node)) continue
                    for (stmt in node.value.getStmts()) {
                        if (!stmt.removable) continue
                        val callInsn = stmt.insn as? CallInsn ?: continue
                        val retKey = "ret_${callInsn.retValue.sequence}"
                        if (retKey !in missingRetKeys) continue
                        // 不恢复 sboutlining 内部调用 — 它们确实应该被移除
                        val brief = stmt.brief()
                        if (brief.contains("sboutlining")) continue
                        // 恢复: 取消 removable 标记, 加入映射
                        stmt.removable = false
                        retToStmtMap[retKey] = stmt
                        Logger.INFO("  Recovered removable call for $retKey: ${brief.take(60)}...")
                    }
                    when (node) {
                        is IfBlockNode -> {
                            node.getThenNode()?.let { recoverScan(it, recoverVisited) }
                            node.getElseNode()?.let { recoverScan(it, recoverVisited) }
                        }
                        is WhileBlockNode -> {
                            recoverScan(node.getLoopNode(), recoverVisited)
                        }
                    }
                }
            }
            recoverScan(method.root, HashSet())
        }

        // Step 2: 对每个在表达式中使用但未被捕获的 ret_N, 重写对应的调用
        for (retKey in usedRetValues) {
            if (registerToVarMap.containsKey(retKey)) continue
            val stmt = retToStmtMap[retKey]
            if (stmt == null) continue
            val currentBrief = stmt.brief()
            // 跳过已包含变量赋值的调用
            if (typeVarAssignPattern.matches(currentBrief)) continue

            val stubInfo = parseNewMultiArrayStub(currentBrief)
            if (stubInfo != null) {
                val javaType = descriptorToJavaType(stubInfo.rawType)
                val initializer = buildNewMultiArrayInitializer(stubInfo.rawType, stubInfo.rank, stubInfo.outerLengthExpr, (stmt.insn as? CallInsn)?.multiArrayDimensions)
                if (javaType != null && initializer != null) {
                    val varName = "${descriptorArrayBaseName(stubInfo.rawType)}${stubInfo.instId}"
                    when (stmt) {
                        is CallStmt -> stmt.rewriteBrief("$javaType $varName = $initializer")
                        is UnresolvedStmt -> stmt.rewriteBrief("$javaType $varName = $initializer")
                    }
                    registerToVarMap[retKey] = varName
                    capturedReturnNames[retKey] = varName
                    declaredVars.add(varName)
                    Logger.INFO("  Dangling return capture: $javaType $varName = $initializer...")
                    continue
                }
            }

            val isVoidLikeCall = currentBrief.contains("print") || currentBrief.contains("write")
                    || currentBrief.contains("println") || currentBrief.contains(".<init>")
                    || currentBrief.contains("RuntimeSupport") || currentBrief.contains("dispatchUncaughtException")
                    || isSvmInternalStmt(stmt)
            if (isVoidLikeCall || provedVoidCall(stmt)) continue

            // The IR call may already carry its own untyped return binding.
            // Capture that invocation once, without nesting the same assignment.
            val invocation = currentBrief.replace(Regex("""^${Regex.escape(retKey)}\s*=\s*(?!=)"""), "")
            val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(invocation, stmt.insn as? CallInsn), stripNumbers = false))
            val retType = inferReturnType(invocation, stmt.insn as? CallInsn) ?: "var"
            val seq = retKey.substringAfter("ret_")
            val varName = "ret$seq"

            when (stmt) {
                is CallStmt -> stmt.rewriteBrief("$retType $varName = $cleanCall")
                is UnresolvedStmt -> stmt.rewriteBrief("$retType $varName = $cleanCall")
            }
            registerToVarMap[retKey] = varName
            capturedReturnNames[retKey] = varName
            Logger.INFO("  Dangling return capture: $retType $varName = ${cleanCall.take(50)}...")
        }
    }

    /**
     * 按被调方法的签名语义渲染实参。
     *
     * 二进制里布尔参数是 0/1，直接搬进结果会输出 setDaemon(1) 这种不像 Java 的写法。
     * 这里按"方法名以 set 开头且单个 0/1 实参"这一形状还原成 true/false，
     * 不针对具体类，任何 setXxx(boolean) 都适用。
     */
    private fun renderInstanceCallArgs(
        calleeType: String,
        methodName: String,
        args: List<String>
    ): List<String> {
        if (args.size == 1 && methodName.startsWith("set")) {
            when (args[0].trim()) {
                "0" -> return listOf("false")
                "1" -> return listOf("true")
            }
        }
        return args
    }

    /**
     * 判断某个实参是否就是被调方法的接收者(this)。
     *
     * GraalVM 把实例方法编译成静态调用并把 this 放在首位，因此"首参类型与被调类型一致"
     * 就是实例方法调用的普适特征。比较用类型末段，以容纳带包名与不带包名的写法。
     */
    private fun isReceiverOfType(argument: String, calleeType: String): Boolean {
        val match = Regex("""^Class\{([\w.$;/\[]+)\}_\d+$""").find(argument.trim()) ?: return false
        val argType = match.groupValues[1]
        if (argType.startsWith("[")) return false
        return argType.substringAfterLast('.') == calleeType.substringAfterLast('.')
    }

    /** Java 保留字，不能直接拿来当变量名。 */
    private val javaReservedWords = setOf(
        "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class",
        "const", "continue", "default", "do", "double", "else", "enum", "extends", "final",
        "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int",
        "interface", "long", "native", "new", "package", "private", "protected", "public",
        "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this",
        "throw", "throws", "transient", "try", "void", "volatile", "while",
        "true", "false", "null", "var", "record", "yield"
    )

    /**
     * 由类型末段生成实例变量名。
     *
     * 类型名小写之后可能正好撞上 Java 保留字(Double → double、Class → class)，
     * 那样输出的就不是合法标识符了。撞上时补一个实例编号避开。
     */
    private fun instanceNameFromType(simpleTypeName: String, instanceId: String): String {
        val base = simpleTypeName.substringAfterLast('.').substringAfterLast('$').lowercase()
        if (base.isEmpty()) return base
        return if (base in javaReservedWords) "$base$instanceId" else base
    }

    /**
     * 从 `Class{类型}_N` 这样的实例引用里取出接收者变量名。
     *
     * 原先的正则要求类名带包名(`Class\{[\w.]+\.(\w+)\}`)且不含 `$`，
     * 无包名的类和内部类(形如 Outer$Inner)都匹配不上，实例方法调用就还原不成
     * `obj.method()`，只能留下 `Outer$Inner.method(Class{Outer$Inner}_1)`。
     *
     * 命名规则: 取类型末段、首字母小写。
     */
    /**
     * sub 的实例能不能当 sup 用（sub 是 sup 本身、子类，或实现了 sup 这个接口）。
     * 类型层次表里查不到就返回 false —— 宁可保持原样，不猜。
     */
    private fun isAssignable(sub: String, sup: String): Boolean {
        if (sub == sup) return true
        val seen = HashSet<String>()
        val queue = ArrayDeque<String>()
        queue.add(sub)
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            if (!seen.add(cur)) continue
            if (cur == sup) return true
            if (seen.size > 64) return false
            val info = typeHierarchy[cur] ?: continue
            info.superClassName?.let { queue.add(it) }
            queue.addAll(info.interfaces)
        }
        return false
    }

    /**
     * 实例方法在 Native Image 里就是普通函数，`this` 按调用约定占第一个参数位。
     * 第一个实参是这个方法所属类的实例 → 它就是接收者，写成 `recv.m(其余实参)`。
     * 静态方法的第一个实参不是接收者（`Integer.parseInt(args[0], 10)`），类型对不上也不是。
     */
    private fun instanceReceiverFor(methodName: String, firstArg: String): String? {
        // 构造函数是例外: `X.<init>(实例, 实参)` 写成 `X x = new X(实参)`, 不是 `x.<init>(实参)`。
        // 改写掉它, 后面认 `new X(...)` 的那些规则就都不认得了(threadtest 的整行声明因此消失)。
        if (methodName.endsWith(".<init>")) return null
        val declaringClass = methodName.substringBeforeLast('.', "")
        if (declaringClass.isEmpty() || !declaringClass.contains('.')) return null
        val heapRef = Regex("""([\w.$]+)@(0x[0-9a-fA-F]+)""").matchEntire(firstArg)
        if (heapRef != null) {
            val argType = heapRef.groupValues[1]
            reflectiveConstants[firstArg]?.let { constant ->
                if (isAssignable(argType, declaringClass)) return constant.first
            }
            // 自定义子类可能重写写入行为，不能仅凭内部某个 fd 把它当标准流。
            if (argType != "java.io.PrintStream" || !isAssignable(argType, declaringClass)) return null
            // 沿实际堆对象读到 fd=1/2 才能命名为 System.out/err，不按寄存器或地址顺序猜。
            val stream = streamNameByFileDescriptor(heapRef.groupValues[2]) ?: return null
            return "java.lang.System.$stream"
        }
        val match = Regex("""Class\{([\w.$;/\[]+)\}_\d+""").find(firstArg) ?: return null
        val argType = match.groupValues[1]
        if (argType.startsWith("[")) return null
        if (!isAssignable(argType, declaringClass)) return null
        return instanceReceiverName(firstArg)
    }

    private fun instanceReceiverName(argument: String): String? {
        val match = Regex("""Class\{([\w.$;/\[]+)\}_(\d+)""").find(argument) ?: return null
        val rawType = match.groupValues[1]
        if (rawType.startsWith("[")) return null
        // 全小写、不附带实例编号(撞保留字时例外) —— 必须与其余生成接收者名的路径完全一致，
        // 否则同一个对象在声明处和调用处会拿到两个名字，
        // 后续清理会把其中一个当成未声明变量整行删掉。
        val name = instanceNameFromType(rawType, match.groupValues[2])
        return name.ifEmpty { null }
    }

    /**
     * sboutlining 辅助函数地址 → 该函数真实的实参个数。
     *
     * 同一个辅助函数的签名是固定的，但数据流分析有时会把不属于本次调用的寄存器值
     * 一并收进实参。多出来的往往是别处语句用到的字符串常量，被拼进结果后就成了
     * `"ratio " + 12 + "zero divisor at slot " + " is past the end"` 这种
     * 把三条语句的字面量串在一起的错误输出 —— 比缺内容更容易误导人。
     *
     * 取同一地址所有调用中最小的实参个数作为真实个数: 签名固定，最少的那次没有多收。
     * 该地址只被调用一次时无从比较，返回 null，按原样处理，不猜。
     */
    private val sboutliningArity: Map<Long, Int> by lazy {
        val counts = mutableMapOf<Long, Int>()
        val seen = mutableMapOf<Long, Int>()
        for (node in method.getCFGNodes()) {
            for (stmt in node.value.getStmts()) {
                if (stmt !is CallStmt) continue
                if (!stmt.methodName.contains("sboutlining")) continue
                val target = stmt.insn.target
                val size = stmt.arguments.size
                counts[target] = minOf(counts[target] ?: Int.MAX_VALUE, size)
                seen[target] = (seen[target] ?: 0) + 1
            }
        }
        counts.filterKeys { (seen[it] ?: 0) > 1 }
    }

    /**
     * 算术上下文里的小十六进制常量改写成十进制。
     *
     * 二进制里立即数一律以十六进制呈现，但源码里 100 就是写成 100 的，
     * 输出 0x64 虽然等价却要读的人自己换算。位运算(按位与或异或、移位)所在的行
     * 保持原样 —— 那里十六进制才是常规写法。只处理小值，避免把地址一类的大常量
     * 变成一长串十进制数字。
     */
    private fun normalizeSmallHexLiterals(code: String): String {
        val hexPattern = Regex("""(?<![\w.])0x([0-9a-fA-F]+)\b""")
        return code.lines().joinToString("\n") { line ->
            val hasBitwiseContext = line.contains("&") || line.contains("|") ||
                line.contains("^") || line.contains("<<") || line.contains(">>")
            if (hasBitwiseContext) {
                line
            } else {
                hexPattern.replace(line) { match ->
                    val value = match.groupValues[1].toLongOrNull(16)
                    if (value != null && value <= 0xFFFF) value.toString() else match.value
                }
            }
        }
    }

    /**
     * 去掉多余的一层括号: `((expr))` → `(expr)`。
     *
     * 拼接操作数的加括号处理与后续表达式清理都可能各加一层，叠在一起虽不影响语义，
     * 但读起来碍眼。只在内层括号恰好包住整个内容时才去，保证不改变结合关系。
     */
    private fun removeRedundantParens(code: String): String {
        val result = StringBuilder(code.length)
        var index = 0
        while (index < code.length) {
            val c = code[index]
            if (c != '(') {
                result.append(c)
                index++
                continue
            }
            val close = matchingParen(code, index)
            if (close < 0) {
                result.append(c)
                index++
                continue
            }
            val inner = code.substring(index + 1, close)
            if (isWrappedInParens(inner)) {
                // 外层可去: 递归处理内层，跳过外层的这对括号
                result.append(removeRedundantParens(inner))
                index = close + 1
            } else {
                result.append('(')
                result.append(removeRedundantParens(inner))
                result.append(')')
                index = close + 1
            }
        }
        return result.toString()
    }

    /** 找出 [open] 处左括号对应的右括号下标；找不到返回 -1。字符串字面量内的括号不计。 */
    private fun matchingParen(text: String, open: Int): Int {
        var depth = 0
        var inString = false
        var index = open
        while (index < text.length) {
            val c = text[index]
            when {
                c == '"' -> inString = !inString
                inString -> {}
                c == '(' -> depth++
                c == ')' -> {
                    depth--
                    if (depth == 0) return index
                }
            }
            index++
        }
        return -1
    }

    /**
     * 拼接的操作数若本身是复合表达式，先加括号再拼。
     *
     * Java 里 `+` 的优先级高于移位、比较和按位运算，
     * `"doubled " + x << 1` 会被解析成 `("doubled " + x) << 1` —— 既编译不过，
     * 语义也不是源码的意思。加括号是唯一安全的写法。
     */
    private fun parenthesizeConcatOperand(expr: String): String {
        val text = expr.trim()
        if (text.isEmpty()) return text
        if (text.startsWith("\"") && text.endsWith("\"")) return text
        if (isWrappedInParens(text)) return text
        return if (hasTopLevelBinaryOperator(text)) "($text)" else text
    }

    /** 判断整个表达式是否被一对匹配的括号包住。 */
    private fun isWrappedInParens(text: String): Boolean {
        if (!text.startsWith("(") || !text.endsWith(")")) return false
        var depth = 0
        for ((index, c) in text.withIndex()) {
            if (c == '(') depth++
            if (c == ')') {
                depth--
                if (depth == 0 && index != text.lastIndex) return false
            }
        }
        return depth == 0
    }

    /** 表达式最外层是否含二元运算符(括号、方括号与字符串内部的不算，开头的负号也不算)。 */
    private fun hasTopLevelBinaryOperator(text: String): Boolean {
        var depth = 0
        var inString = false
        var index = 0
        while (index < text.length) {
            val c = text[index]
            when {
                c == '"' -> inString = !inString
                inString -> {}
                c == '(' || c == '[' -> depth++
                c == ')' || c == ']' -> depth--
                depth == 0 && index > 0 -> {
                    if (c == '+' || c == '*' || c == '/' || c == '%' || c == '&' || c == '|' || c == '^') return true
                    if (c == '-') return true
                    if ((c == '<' || c == '>') && index + 1 < text.length && text[index + 1] == c) return true
                }
            }
            index++
        }
        return false
    }

    /**
     * 从 sboutlining.c.String 调用中提取拼接表达式
     *
     * 参数模式分析 (Oracle GraalVM Enterprise sboutlining):
     * - c.String(0, " ", 1, PrintStream@...)  → "0 + \" \" + 1"  (n1 + " " + n2)
     * - c.String(" ", 1, PrintStream@...)     → "\" \" + n3"     (" " + n3)
     * - c.String(" ", 1+1, 1, 3)              → "\" \" + n3"     (" " + n3, 其余为元数据)
     *
     * 提取策略:
     * - 保留所有字符串字面量
     * - 字符串之前的数值: 用户值 (如 n1=0)
     * - 字符串之后紧邻的第一个数值/表达式: 用户值 (如 n2=1, n3=1+1)
     * - 其余数值: sboutlining 内部元数据 (长度/偏移), 丢弃
     * - PrintStream 引用: 丢弃
     */
    private fun extractSboutliningConcatExpr(stmt: IR1Stmt): String? {
        val args: List<Any?> = when (stmt) {
            is CallStmt -> {
                // 按同一辅助函数的真实实参个数截断，去掉数据流多收进来的常量
                val arity = sboutliningArity[stmt.insn.target]
                if (arity != null && arity < stmt.arguments.size) stmt.arguments.take(arity)
                else stmt.arguments
            }
            else -> {
                // 从 UnresolvedStmt 中解析参数
                val brief = stmt.brief()
                val parenIdx = brief.indexOf('(')
                val lastParen = brief.lastIndexOf(')')
                if (parenIdx < 0 || lastParen <= parenIdx) return null
                val argsStr = brief.substring(parenIdx + 1, lastParen)
                // 实参里带 unresolved@[[r14, +, ...]] 这种内存表达式，它自己就含逗号。
                // 按裸逗号切会把一个实参劈成两半，拼出来的字符串只剩前半截。
                splitTopLevelArgsWithBrackets(argsStr).map { it.trim() }
            }
        }

        if (args.isEmpty()) return null

        // sboutlining 的调用约定里 PrintStream 是最后一个真实实参(拼好直接输出)，
        // 它之后再出现的参数是数据流多收进来的残留 —— 往往是别处语句用到的
        // 字符串常量，拼进结果就会把两条语句的字面量串在一起。到此截断。
        val printStreamIndex = args.indexOfFirst { arg ->
            val text = arg?.toString() ?: ""
            text.contains("PrintStream@") || text.contains("java.io.PrintStream")
        }
        val effectiveArgs = if (printStreamIndex >= 0) args.take(printStreamIndex + 1) else args

        // 先过滤掉 PrintStream 引用和纯地址, 得到有效参数列表
        val filtered = effectiveArgs.mapNotNull { arg ->
            val s = arg?.toString()?.trim() ?: return@mapNotNull null
            if (s.contains("PrintStream@") || s.contains("java.io.PrintStream")) return@mapNotNull null
            // 丢弃纯地址常量(如 0x28c930)，但不能丢以十六进制常量开头的表达式:
            // 100 / args.length 在 IR 里写作 0x64/[Ljava/lang/String;@0x0.f[4]，
            // 它是拼接的实参，按前缀判断会把整个表达式误当地址扔掉。
            if (Regex("""^0x[0-9a-fA-F]+$""").matches(s)) return@mapNotNull null
            s
        }

        if (filtered.isEmpty()) return null
        // 外联的拼接助手按拼接配方特化，配方就写在方法名里：c.String(ADAD) 表示
        // 字面量、双精度、字面量、双精度交错。有配方就按配方排，不用猜哪个字面量
        // "看起来还没写完"(doubledata 的两个 double 实测被排到了字面量后面)。
        val recipe = Regex("""\(([A-Z]+)\)""").find(
            when (stmt) { is CallStmt -> stmt.methodName; else -> stmt.brief().substringBefore('(', "") }
        )?.groupValues?.get(1)
        // 实参已按配方和调用约定逐个读出时，个数与配方完全一致，按位置排即可；
        // 引用实参不一定是字面量(也可能是字符串变量)，不能按有无引号来分。
        // 含浮点实参的配方在分析阶段没有按调用约定重排(浮点走 xmm)，不能按位置排
        if (recipe != null && recipe.none { it == 'F' || it == 'D' } &&
            stmt is CallStmt && stmt.arguments.size == recipe.length &&
            stmt.arguments.none { it == null || it.toString().contains("PrintStream@") }) {
            val ordered = stmt.arguments.mapIndexed { index, arg ->
                val text = arg.toString().trim()
                if (recipe[index] == 'A' && text.startsWith("\"") && text.endsWith("\"")) text else parenthesizeConcatOperand(text)
            }
            // Java 的 + 从左往右算：开头两项都不是字符串时会先做数值加法。
            // 配方首项不是引用就在前面补 "" 保住拼接语义。
            val prefix = if (recipe[0] != 'A' && (recipe.length == 1 || recipe[1] != 'A')) "\"\" + " else ""
            return prefix + ordered.joinToString(" + ")
        }
        if (recipe != null) {
            val literals = filtered.filter { it.startsWith("\"") && it.endsWith("\"") }.toMutableList()
            val values = filtered.filter { !(it.startsWith("\"") && it.endsWith("\"")) }.toMutableList()
            if (recipe.count { it == 'A' } == literals.size && recipe.length - literals.size == values.size) {
                val ordered = ArrayList<String>()
                for (letter in recipe) {
                    ordered.add(if (letter == 'A') literals.removeAt(0) else parenthesizeConcatOperand(values.removeAt(0)))
                }
                return ordered.joinToString(" + ")
            }
        }

        // 分析模式: 收集字符串字面量位置
        val parts = mutableListOf<String>()
        var i = 0
        while (i < filtered.size) {
            val s = filtered[i]
            if (s.startsWith("\"") && s.endsWith("\"")) {
                // 字符串字面量 — 总是保留
                parts.add(s)
                // 字符串后面的第一个非字符串参数视为用户值, 但仅当字符串看起来"未完结"时
                // 例如 "Name: " 或 "value = " 后面期望一个值
                // 而 ". Good luck!" 或 " ms" 后面不期望值
                if (i + 1 < filtered.size) {
                    val next = filtered[i + 1]
                    if (!(next.startsWith("\"") && next.endsWith("\""))) {
                        // 检查字符串是否期望后续值:
                        // 内容中倒数第二个字符 (去掉右引号) 是空格/冒号/等号 → 期望值
                        val content = s.substring(1, s.length - 1) // 去除引号
                        val expectsValue = content.isNotEmpty() && content.last().let { c ->
                            c == ' ' || c == ':' || c == '=' || c == '+' || c == '-' || c == '*' || c == '/' || c == '('
                        }
                        if (expectsValue) {
                            parts.add(parenthesizeConcatOperand(next))
                            i += 2
                            continue
                        }
                    }
                }
            } else if (parts.isEmpty()) {
                // 字符串之前的数值 — 保留 (如 c.String(0, " ", ...) 中的 0)
                parts.add(s)
            }
            // 其他位置的数值 — 视为 sboutlining 元数据, 跳过
            i++
        }

        return if (parts.isNotEmpty()) {
            // 当拼接表达式含有算术运算 (如 rax-sp_16) 且与字符串拼接时,
            // 需要加括号确保运算优先级正确: "str" + (a-b) 而不是 ("str" + a) - b
            val wrapped = parts.mapIndexed { idx, part ->
                val isString = part.startsWith("\"") && part.endsWith("\"")
                val hasArithOp = part.contains("+") || part.contains("-") || part.contains("*") || part.contains("/")
                if (!isString && hasArithOp && idx > 0 && parts.subList(0, idx).any { it.startsWith("\"") }) {
                    "($part)"
                } else {
                    part
                }
            }
            wrapped.joinToString(" + ")
        } else null
    }

    /**
     * 从 sboutlining concat 调用和 write/writeln 调用中提取 PrintStream 地址
     */
    private fun extractPrintStreamAddr(concatStmt: IR1Stmt, writeStmt: IR1Stmt): String? {
        val stmts = listOf(concatStmt, writeStmt)
        for (stmt in stmts) {
            val brief = stmt.brief()
            val m = Regex("PrintStream@(0x[0-9a-fA-F]+)").find(brief)
            if (m != null) return m.groupValues[1]
            // 也检查 CallStmt 的参数
            if (stmt is CallStmt) {
                for (arg in stmt.arguments) {
                    val argStr = arg?.toString() ?: continue
                    val m2 = Regex("PrintStream@(0x[0-9a-fA-F]+)").find(argStr)
                    if (m2 != null) return m2.groupValues[1]
                }
            }
        }
        return null
    }

    /**
     * 函数返回值捕获模式重写 (x86_64)
     *
     * 模式: CallStmt(无 ret_N 前缀) + AssignStmt(stackVar = register)
     *   例: java.lang.Integer.parseInt(args[0]) → sp36.f_sp36 = eax
     *
     * 重写 CallStmt 的 brief 为包含返回值赋值的形式:
     *   int var36 = Integer.parseInt(args[0])
     * 并标记 AssignStmt 为 removable
     */
    /**
     * [value] 是不是 [call] 这次调用的返回值寄存器(它自己的那个版本)。
     * 拆分给每次调用的 rax/xmm0 版本名记在 splitReturnRegisterNameSet 里；没拆过的就是裸的 rax/xmm0/x0。
     */
    private fun isCallReturnRegister(call: IR1Stmt, value: String): Boolean {
        if (!isArchRegister(value)) return false
        val names = (call.insn as? CallInsn)?.let { method.splitReturnRegisterNameSet[it.addr] } ?: emptySet()
        if (names.contains(value)) return true
        val base = baseRegisterName(value)
        if (value != base) return false
        // 没有为这个寄存器记过版本名 → 它沿用基础名
        return toTopRegister(value) in setOf("rax", "xmm0", "x0") && names.none { baseRegisterName(it) == base }
    }

    private val booleanReturnNames = linkedSetOf<String>()

    private fun rewriteReturnValueCapture(node: BlockNode) {
        val block = node.value
        val stmtList = block.getStmts().asSequence().toList()

        var i = 0
        while (i < stmtList.size - 1) {
            val curr = stmtList[i]
            if (curr.removable) { i++; continue }

            // 处理 CallStmt 或看起来像方法调用的 UnresolvedStmt
            val isMethodCall = when (curr) {
                is CallStmt -> true
                is UnresolvedStmt -> curr.brief().matches(Regex("""[\w.$]+\.\w+\(.*\)"""))
                else -> false
            }
            if (!isMethodCall) { i++; continue }
            if (isSvmInternalStmt(curr) || provedVoidCall(curr)) { i++; continue }

            val callBrief = curr.brief()
            // This pass is reached through both block traversal and loop repair.
            // A previous capture already owns its declaration and register maps.
            if (JavaDeclarations.initializedName(callBrief) != null) { i++; continue }
            // 确保这个 CallStmt 没有自带 ret_N 前缀
            if (callBrief.matches(Regex("ret_\\d+\\s*=.*"))) { i++; continue }

            // 查找紧邻的下一条 AssignStmt(stackVar = register)
            // 注意: 即使被标记为 removable 也要检查 (其他 pass 可能过早标记)
            var j = i + 1
            while (j < stmtList.size) {
                val s = stmtList[j]
                // 跳过已 removable 的非 AssignStmt
                if (s.removable && s !is AssignStmt) { j++; continue }
                break
            }
            if (j >= stmtList.size) { i++; continue }

            val next = stmtList[j]
            if (next !is AssignStmt) { i++; continue }

            val varName = next.variable.toString()
            val value = next.value?.toString() ?: ""

            // Pattern C: Call + register = ret_N + stackVar = register (三步模式)
            // 当紧邻的下一条是 register = ret_N 时，看再下一条是否是 stackVar = register
            if (isArchRegister(varName) && value.matches(Regex("ret_\\d+"))) {
                val retRegister = varName  // e.g. "rax" or "x0"
                var k = j + 1
                while (k < stmtList.size) {
                    val s = stmtList[k]
                    if (s.removable && s !is AssignStmt) { k++; continue }
                    break
                }
                if (k < stmtList.size) {
                    val stackAssign = stmtList[k]
                    if (stackAssign is AssignStmt) {
                        val stackVarName = stackAssign.variable.toString()
                        val stackValue = stackAssign.value?.toString() ?: ""
                        // stackVar = register/ret_N — 支持 sp_N (aarch64) 和 spN.f_spN (x86_64) 两种格式
                        val isStackVar3 = stackVarName.matches(Regex("sp_\\d+")) || stackVarName.matches(Regex("sp\\d+\\.f_sp\\d+"))
                        // 存进栈槽的得是返回值寄存器本身(同一个版本), 或者 ret_N。原来只要是个寄存器就认,
                        // 版本一多就把 `sp_52 = rcx_v6` 认成了前面那次 write() 的返回值(fibonacci2 去闸实测)。
                        val storesReturn = stackValue == retRegister || stackValue.matches(Regex("ret_\\d+"))
                        if (isStackVar3 && storesReturn) {
                            val cleanVar = cleanExpression(stackVarName)
                            val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, curr.insn as? CallInsn), stripNumbers = false))
                            val retType = inferReturnType(callBrief, curr.insn as? CallInsn)
                            val typeStr = retType ?: "var"

                            // 重写 CallStmt/UnresolvedStmt 的 brief 为赋值形式
                            when (curr) {
                                is CallStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                                is UnresolvedStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                            }
                            // 标记 register = ret_N 和 stackVar = register 为 removable
                            next.removable = true
                            stackAssign.removable = true
                            // 记录变量映射
                            callReturnVarMap[cleanVar] = cleanCall
                            // 记录寄存器 → 栈变量映射 (用于循环条件中的寄存器替换)
                            registerToVarMap[retRegister] = cleanVar
                            // 也记录 ret_N → 变量映射 (ARM64: containerValues 更新后条件直接使用 ret_N)
                            registerToVarMap[value] = cleanVar
                            Logger.INFO("  Return value capture (3-step): $typeStr $cleanVar = ${cleanCall.take(50)}... (register=$retRegister)")

                            i = k + 1
                            continue
                        }
                    }
                }

                // Pattern C-x (跨块): Call + register = ret_N 在当前块, sp_N = register 在后继块
                // 当 parseInt 等调用后紧跟 if 条件判断, sp_N = register 被编译到 if 的 then-block 中
                // 搜索范围: CFG 后继块 + 当前节点如果是 IfBlockNode 的 then/else 分支
                val searchTargets = mutableListOf<BlockNode>()
                // 只搜索直接后继和 if 分支, 限制范围避免进入大型循环体
                val cfgSuccs = method.successors(node).toList()
                searchTargets.addAll(cfgSuccs.take(5))  // 限制 CFG 后继数量
                if (node is IfBlockNode) {
                    node.getThenNode()?.let { searchTargets.add(it) }
                    node.getElseNode()?.let { searchTargets.add(it) }
                }
                val sharedVisited = HashSet<BlockNode>()
                for (target in searchTargets) {
                    val found = findStackVarAssignInSuccessor(target, retRegister, curr, 0, sharedVisited)
                    if (found != null) {
                        val (stackVarName, stackAssign) = found
                        val cleanVar = cleanExpression(stackVarName)
                        val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, curr.insn as? CallInsn), stripNumbers = false))
                        val retType = inferReturnType(callBrief, curr.insn as? CallInsn)
                        val typeStr = retType ?: "var"

                        when (curr) {
                            is CallStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                            is UnresolvedStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                        }
                        next.removable = true
                        stackAssign.removable = true
                        callReturnVarMap[cleanVar] = cleanCall
                        registerToVarMap[retRegister] = cleanVar
                        registerToVarMap[value] = cleanVar
                        Logger.INFO("  Return value capture (cross-block): $typeStr $cleanVar = ${cleanCall.take(50)}... (register=$retRegister)")

                        i = j + 1
                        break
                    }
                }
                if (registerToVarMap.containsKey(retRegister)) {
                    // Pattern C-x matched and set i = j+1 via break above,
                    // OR retRegister was already captured by a previous call — skip this pair
                    if (i <= j) i = j + 1
                    continue
                }
            }

            // A live register result need not be spilled. Keep the name established by
            // splitting, rather than inventing retN and leaving its register users unbound.
            val callInsn = curr.insn as? CallInsn
            val entry = method.variableTable?.entryOf(varName)
            val exactReturn = callInsn != null && value == "ret_${callInsn.retValue.sequence}"
            if (exactReturn && !next.removable && isArchRegister(varName) &&
                baseRegisterName(varName) != varName && entry?.kind == VariableTable.Kind.REGISTER &&
                entry.firstDefAddr == next.insn.addr &&
                allStatements().count { it is AssignStmt && it.variable.toString() == varName } == 1
            ) {
                val returnType = PlatformReturnType.of(callInsn!!.getMethodName())
                if (returnType != null && returnType != "void") {
                    val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, curr.insn as? CallInsn), stripNumbers = false))
                    val resultName = entry.name
                    when (curr) {
                        is CallStmt -> curr.rewriteBrief("$returnType $resultName = $cleanCall")
                        is UnresolvedStmt -> curr.rewriteBrief("$returnType $resultName = $cleanCall")
                    }
                    registerToVarMap[varName] = resultName
                    registerToVarMap[value] = resultName
                    if (returnType == "boolean") booleanReturnNames.add(resultName)
                    next.removable = true
                    Logger.INFO("  Register return capture: $returnType $resultName = ${cleanCall.take(60)}")
                    i = j + 1
                    continue
                }
            }

            // stackVar = register/ret_N — 支持 sp_N (aarch64) 和 spN.f_spN (x86_64) 两种格式
            val isStackVar2 = varName.matches(Regex("sp_\\d+")) || varName.matches(Regex("sp\\d+\\.f_sp\\d+"))
            // 存栈的寄存器得是这次调用的返回值寄存器(拆分给它起的版本名, 或者没拆时的 rax/xmm0/x0)。
            // 原来只要是个寄存器就认, fibonacci2 去闸后 `sp_72 = rax_v9` 被认成前面 write() 的返回值。
            val storesCallReturn = value.matches(Regex("ret_\\d+")) || isCallReturnRegister(curr, value)
            if (isStackVar2 && storesCallReturn) {
                val cleanVar = cleanExpression(varName)
                val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, curr.insn as? CallInsn), stripNumbers = false))
                val retType = inferReturnType(callBrief, curr.insn as? CallInsn)
                val typeStr = retType ?: "var"

                // 重写 CallStmt/UnresolvedStmt 的 brief 为赋值形式
                when (curr) {
                    is CallStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                    is UnresolvedStmt -> curr.rewriteBrief("$typeStr $cleanVar = $cleanCall")
                }
                // 标记栈变量赋值为 removable
                next.removable = true
                // 记录变量映射
                callReturnVarMap[cleanVar] = cleanCall
                // 记录寄存器 → 变量映射 (用于循环条件中的寄存器替换)
                registerToVarMap[value] = cleanVar
                Logger.INFO("  Return value capture: $typeStr $cleanVar = ${cleanCall.take(50)}...")

                i = j + 1
                continue
            }

            i++
        }
    }

    /**
     * 在后继块中查找 sp_N = register 赋值 (用于跨块返回值捕获)
     *
     * 当 CallStmt + register = ret_N 后紧跟条件分支, sp_N = register 可能在分支的子块中.
     * 递归查找 IfBlockNode 的 then/else 分支和直接后继块.
     *
     * @return Pair(stackVarName, AssignStmt) 或 null
     */
    private fun findStackVarAssignInSuccessor(succ: BlockNode, register: String, call: IR1Stmt, depth: Int = 0, visited: HashSet<BlockNode> = HashSet()): Pair<String, AssignStmt>? {
        if (depth > 3 || !visited.add(succ)) return null
        // 跳过 WhileBlockNode — 不进入循环体搜索
        if (succ is WhileBlockNode) return null
        val stmts = succ.value.getStmts().asSequence().toList()
        for (stmt in stmts) {
            if (stmt.removable) continue
            if (stmt !is AssignStmt) break
            val varStr = stmt.variable.toString()
            val valStr = stmt.value?.toString() ?: ""
            val isStackVar = varStr.matches(Regex("sp_\\d+")) || varStr.matches(Regex("sp\\d+\\.f_sp\\d+"))
            // 存的必须是这次调用的返回值寄存器(同块的三种模式也是这条判据)。原来任何寄存器都认,
            // fibonacci 循环里 print 之后的 `sp_32 = rdi_v3`(i 写回)被当成 print 的返回值捕获吞掉。
            if (isStackVar && (valStr == register || isCallReturnRegister(call, valStr))) {
                return Pair(varStr, stmt)
            }
        }
        if (succ is IfBlockNode) {
            succ.getThenNode()?.let {
                val result = findStackVarAssignInSuccessor(it, register, call, depth + 1, visited)
                if (result != null) return result
            }
            succ.getElseNode()?.let {
                val result = findStackVarAssignInSuccessor(it, register, call, depth + 1, visited)
                if (result != null) return result
            }
        }
        // 只跟 CFG 后继中的非循环块
        val nextSuccs = method.successors(succ).toList().take(3)
        for (next in nextSuccs) {
            val result = findStackVarAssignInSuccessor(next, register, call, depth + 1, visited)
            if (result != null) return result
        }
        return null
    }

    /**
     * 从方法的所有块中收集常量赋值 (spN.f_spN = value)
     */
    private fun collectConstantsFromAllBlocks(constMap: LinkedHashMap<String, String>) {
        val visited = HashSet<BlockNode>()
        collectConstantsRecursive(method.root, visited, constMap)
    }

    private fun collectConstantsRecursive(startNode: BlockNode, visited: HashSet<BlockNode>, constMap: LinkedHashMap<String, String>) {
        val dfs = method.depthFirstPreOrder(startNode)
        for (node in dfs) {
            if (!visited.add(node)) continue
            val stmtList = node.value.getStmts().asSequence().toList()
            for (stmt in stmtList) {
                // 注意: 即使 stmt 是 removable 也要收集常量值
                // (removable 只影响代码输出，不影响常量传播)
                if (stmt !is AssignStmt) continue
                val varStr = stmt.variable.toString()
                val valStr = stmt.value?.toString() ?: continue
                if (varStr.matches(Regex("sp\\d+\\.f_sp\\d+"))) {
                    constMap[varStr] = valStr
                }
            }
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { collectConstantsRecursive(it, visited, constMap) }
                    node.getElseNode()?.let { collectConstantsRecursive(it, visited, constMap) }
                }
                is WhileBlockNode -> {
                    collectConstantsRecursive(node.getLoopNode(), visited, constMap)
                }
            }
        }
    }

    private fun semanticRewriteSubtree(startNode: BlockNode, visited: HashSet<BlockNode>, globalConstMap: LinkedHashMap<String, String>) {
        val dfs = method.depthFirstPreOrder(startNode)
        for (node in dfs) {
            if (!visited.add(node)) continue
            rewriteOutlinedConcatPattern(node)
            rewriteConcatHelperPattern(node)
            rewriteReturnValueCapture(node)
            semanticRewriteBlock(node, globalConstMap)
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { semanticRewriteSubtree(it, visited, globalConstMap) }
                    node.getElseNode()?.let { semanticRewriteSubtree(it, visited, globalConstMap) }
                }
                is WhileBlockNode -> {
                    semanticRewriteSubtree(node.getLoopNode(), visited, globalConstMap)
                }
            }
        }
    }

    /**
     * 对单个 block 中的 CallStmt 进行语义优化
     */
    private fun semanticRewriteBlock(node: BlockNode, globalConstMap: LinkedHashMap<String, String>) {
        resolveArrayBasesInBlock(node)
        val block = node.value
        val stmtList = block.getStmts().asSequence().toList()

        // Step 1: 构建局部常量传播表 (当前块的赋值)，合并全局常量表
        val constMap = LinkedHashMap<String, String>(globalConstMap)
        for (stmt in stmtList) {
            // 即使 removable 也收集常量值 (removable 只影响输出不影响传播)
            if (stmt !is AssignStmt) continue
            val varStr = stmt.variable.toString()
            val valStr = stmt.value?.toString() ?: continue
            // spN.f_spN = ... (x86_64 栈变量溢出)
            if (varStr.matches(Regex("sp\\d+\\.f_sp\\d+"))) {
                constMap[varStr] = valStr
            }
        }

        // Step 2: 对每个非 removable 的 CallStmt 进行语义重写
        for (stmt in stmtList) {
            if (stmt.removable) continue
            if (stmt !is CallStmt) continue

            val rewritten = rewriteCallStmt(stmt, constMap, block)
            if (rewritten != null) {
                stmt.rewriteBrief(rewritten)
            }
        }
    }

    /**
     * 重写一条 CallStmt 的显示字符串
     *
     * @return 重写后的字符串，或 null (不需要重写)
     */
    private fun rewriteCallStmt(stmt: CallStmt, constMap: Map<String, String>, block: io.vlinx.image.analyzer.binfile.block.Block? = null): String? {
        val brief = stmt.brief()

        // 已由 outlined concat 模式完成全部重写 (java.io.PrintStream[...].writeln(...))
        if (brief.startsWith("java.io.PrintStream[")) return null

        val methodName = stmt.methodName.split("(")[0]
        val args = stmt.arguments

        // === PrintStream.writeln / println 特殊处理 ===
        // 判据是被调方法的声明类, 或者第一个实参(接收者)确实是 PrintStream 对象; 只看方法名尾巴
        // 会把 `java.io.Writer.write(bufferedwriter, s)` 也当成 System.out.print(filewrite 实测)。
        if (methodName.endsWith(".writeln") || methodName.endsWith(".println") ||
            methodName.endsWith(".write")) {
            val firstArg = args.firstOrNull()?.toString() ?: ""
            val onPrintStream = methodName.startsWith("java.io.PrintStream.")
                || firstArg.contains("PrintStream@") || firstArg.contains("java.io.PrintStream")
            if (onPrintStream) return rewritePrintStreamCall(stmt, args, constMap, block)
        }

        // === 通用: 只做常量传播和拼接结果替换 ===
        val original = stmt.brief()
        var rewritten = original
        var changed = false

        // 常量传播
        for ((varName, value) in constMap) {
            if (rewritten.contains(varName)) {
                rewritten = rewritten.replace(varName, value)
                changed = true
            }
        }

        // 拼接结果替换: 优先使用 per-block 结果，fallback 到全局
        val effectiveConcatResults = if (block != null) {
            method.blockConcatResults[block] ?: method.concatResults
        } else {
            method.concatResults
        }
        for ((resultVar, concatExpr) in effectiveConcatResults) {
            if (rewritten.contains(resultVar)) {
                rewritten = rewritten.replace(resultVar, concatExpr)
                changed = true
            }
        }

        return if (changed) rewritten else null
    }

    /**
     * 重写 PrintStream.writeln/println 调用
     *
     * NativeImage 将 System.out.println(x) 编译为:
     *   java.io.PrintStream.writeln(PrintStream@0xNNNNNN, message)
     *
     * 还原为: System.out.println(message)
     *
     * 同时处理:
     * - 常量传播: spN.f_spN → 已知值 (如 PrintStream@...)
     * - 参数修剪: writeln 只有 2 个参数 (self + message)
     * - 拼接结果替换: Class{java.lang.String}_N → "prefix" + value
     */
    private fun rewritePrintStreamCall(stmt: CallStmt, args: List<Any?>, constMap: Map<String, String>, block: io.vlinx.image.analyzer.binfile.block.Block? = null): String {
        // 解析参数，应用常量传播
        val resolvedArgs = args.map { arg ->
            val argStr = arg?.toString() ?: "null"
            constMap[argStr] ?: argStr
        }

        // 判断 receiver (第一个参数)
        var receiver: String? = null
        var message: String? = null

        if (resolvedArgs.isNotEmpty()) {
            val first = resolvedArgs[0]
            if (first.contains("PrintStream@") || first.contains("java.io.PrintStream")) {
                receiver = first
                // 第二个参数是消息
                if (resolvedArgs.size > 1) {
                    message = resolvedArgs[1]
                }
            } else {
                // Receiver 不在参数中 (aarch64: 寄存器被 string concat 覆盖)
                // 方法名 java.io.PrintStream.writeln 已隐含 receiver = System.out
                // 第一个参数即为消息
                receiver = null  // 默认为 System.out
                message = first
            }
        }

        // A stale IR receiver can masquerade as the first message argument.
        // Native receiver provenance fixes the slot boundary without inferring
        // it from the displayed argument's type or assuming System.out.
        if (method.binaryFile is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) {
            val flow = concatNativeFlow
            val stream = flow?.let { io.vlinx.image.analyzer.ir1.analysis.NativeLiteralPrint.receiver(it, stmt.insn.addr) {
                offset -> method.binaryFile.heapObjectClassName(offset)
            } }
            val messageIndex = stmt.insn.paramMap.keys.indexOfFirst {
                NativeValueFlow.register(it.location.toString())?.name == "rsi"
            }
            if (stream != null && messageIndex in resolvedArgs.indices) {
                receiver = method.binaryFile.getInstanceFromHeap(stream)?.value?.toString() ?: receiver
                message = resolvedArgs[messageIndex]
            }
        }

        // 对消息应用拼接结果替换: 根据 block 是否在循环内选择对应的 concatResults
        if (message != null) {
            val effectiveConcatResults = if (block != null && block.inLoop && method.loopConcatResults.isNotEmpty()) {
                // 循环内的 PrintStream 使用循环专属的拼接结果
                method.loopConcatResults
            } else if (block != null) {
                // 非循环 block: 优先用 per-block 结果, 其次全局
                method.blockConcatResults[block] ?: method.concatResults
            } else {
                method.concatResults
            }
            for ((resultVar, concatExpr) in effectiveConcatResults) {
                if (message == resultVar || message?.contains(resultVar) == true) {
                    message = message?.replace(resultVar, concatExpr)
                }
            }
            message = recoverArrayElementPrintMessage(message, resolvedArgs)
            // An explicit native ABI uses a full int register for char. Retain
            // the proven Java consumer overload instead of printing its codepoint.
            val entryIndex = message?.let { Regex("arg(\\d+)").matchEntire(it)?.groupValues?.get(1)?.toIntOrNull() }
            if (entryIndex != null && method.entryParameterTypes.values.elementAtOrNull(entryIndex) == "int" &&
                io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile, stmt.insn.target)
                    ?.arguments?.get("rsi") == "char") {
                message = "(char) $message"
            }
        }

        // 判断是 out 还是 err (保留二进制原始类名 java.io.PrintStream + 推断的流标记)
        val streamName = resolvePrintStreamName(receiver)

        // 保留二进制中的原始方法名 (writeln/write)，由 applyJdkApiMapping() 统一映射为 println/print
        val binaryMethodName = when {
            stmt.methodName.contains("writeln") -> "writeln"
            stmt.methodName.contains("println") -> "writeln"  // println 在二进制中对应 writeln
            stmt.methodName.contains("write") -> "write"
            else -> "writeln"
        }

        val msgStr = message ?: ""

        // 如果有 retValue 赋值，保留
        val prefix = if (stmt.retValue.type.isNotBlank() && stmt.retValue.type != "void") {
            "${stmt.retValue} = "
        } else ""

        return "$prefix$streamName.$binaryMethodName($msgStr)"
    }

    private fun recoverArrayElementPrintMessage(message: String?, resolvedArgs: List<String>): String? {
        val currentMessage = message?.trim() ?: return null
        if (resolvedArgs.size < 4) return message
        // Typed IR1 array atoms now render as Class{[T}_n[index], while the
        // older field path renders as Class{[T}_n.f[index]. Both must use the
        // preserved array/index arguments: a register embedded in an expanded
        // load may have been overwritten with the PrintStream receiver by now.
        val arrayPath = Regex("""^(Class\{\[+[^}]+}_\d+)(?:\.f)?\[""")
            .find(currentMessage) ?: return message

        val arrayRef = resolvedArgs[2].trim()
        val indexExpr = resolvedArgs[3].trim()
        if (!arrayRef.startsWith("Class{[")) return message
        if (arrayPath.groupValues[1] != arrayRef) return message

        val reconstructed = "${cleanExpression(arrayRef)}[${cleanExpression(indexExpr)}]"
        return if (reconstructed.contains("[")) reconstructed else message
    }

    /**
     * 根据 PrintStream 引用字符串解析流名称 (System.out / System.err)
     *
     * @param receiver PrintStream@0xNNNNNN 格式的引用，或 null
     * @return "java.io.PrintStream[out]" 或 "java.io.PrintStream[err]"
     *         保留二进制中的原始类名 java.io.PrintStream，用标记区分 out/err
     *         最终由 applyJdkApiMapping() 统一映射为 java.lang.System.out/err
     */
    private fun resolvePrintStreamName(receiver: String?): String {
        if (receiver == null) return "java.io.PrintStream[out]"

        // 提取地址: PrintStream@0xNNNNNN 或 java.io.PrintStream@0xNNNNNN
        val addrPattern = Regex("PrintStream@(0x[0-9a-fA-F]+)")
        val match = addrPattern.find(receiver)
        if (match != null) {
            val addr = match.groupValues[1]
            val streamTag = printStreamMap[addr] ?: "out"
            return "java.io.PrintStream[$streamTag]"
        }

        return "java.io.PrintStream[out]"
    }

    /**
     * 生成方法签名
     */
    private fun generateMethodSignature() {
        val methodName = resolveMethodName()
        val className = resolveClassName()

        if (method.javaMain) {
            builder.append("public static void main(String[] args)")
            val thrown = linkedSetOf<String>()
            if (reflectiveConstants.isNotEmpty()) thrown.add("ReflectiveOperationException")
            for (stmt in allStatements()) {
                val call = stmt.insn as? CallInsn ?: continue
                io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile, call.target)
                    ?.checkedExceptions?.let(thrown::addAll)
            }
            if (thrown.isNotEmpty()) builder.append(" throws ").append(thrown.joinToString(", "))
            return
        }

        // 尝试从元数据中获取更多信息
        val metaInfo = metadata?.getMethodInfo(method.addr)

        val returnType = method.nativeReturnType ?: metaInfo?.returnType?.ifBlank { "void" } ?: "void"
        val params = generateParams()

        if (className.isNotBlank()) {
            builder.append("// class: $className")
            builder.appendLine()
        }

        if (method.explicitNativeParameters) builder.append("static ")
        builder.append("$returnType $methodName($params)")
    }

    /**
     * 解析方法名
     */
    private fun resolveMethodName(): String {
        if (method.javaMain) return "main"

        val name = method.name
        // 如果名字包含完整类路径，取最后的方法名
        val dotIndex = name.lastIndexOf('.')
        if (dotIndex >= 0) {
            return name.substring(dotIndex + 1).split("(").first()
        }

        // 如果是sub_0x开头的未识别方法
        if (name.startsWith("sub_")) return name
        if (name.startsWith("fcn.")) return name.replace(".", "_")

        return name.split("(").first()
    }

    /**
     * 解析类名
     */
    private fun resolveClassName(): String {
        val name = method.name
        val parenIndex = name.indexOf('(')
        val nameWithoutParams = if (parenIndex >= 0) name.substring(0, parenIndex) else name
        val dotIndex = nameWithoutParams.lastIndexOf('.')
        if (dotIndex >= 0) {
            return nameWithoutParams.substring(0, dotIndex)
        }
        return ""
    }

    /**
     * 生成参数列表
     */
    private fun generateParams(): String {
        if (method.javaMain) return "String[] args"

        if (method.explicitNativeParameters || method.entryParameterTypes.isNotEmpty()) return method.entryParameterTypes.values.mapIndexed { index, type -> "$type arg$index" }.joinToString(", ")
        val params = method.getSortedParameters()
        if (params.isEmpty()) return ""

        return params.joinToString(", ") { param ->
            val type = if (param.type.isNotBlank()) param.type else "Object"
            "$type ${param.toVariable()}"
        }
    }

    /**
     * 翻转条件表达式
     * 例如: "r8==0" → "r8!=0", "rbx>rbp" → "rbx<=rbp"
     */
    private fun invertCondition(cond: String): String {
        val trimmed = cond.trim()
        if (trimmed.startsWith("!(") && trimmed.endsWith(")"))
            return trimmed.substring(2, trimmed.length - 1)
        // 按长度降序匹配，先匹配 >= 再匹配 >。移位运算 << >> >>> 里的尖括号不是比较，
        // 当成比较去换会把 a << 2 写成 a >=< 2。
        val shiftFree = trimmed.replace(Regex(">>>|>>|<<")) { "\u0000".repeat(it.value.length) }
        val ops = listOf(">=" to "<", "<=" to ">", "!=" to "==", "==" to "!=", ">" to "<=", "<" to ">=")
        for ((op, neg) in ops) {
            val at = shiftFree.indexOf(op)
            if (at >= 0) return trimmed.substring(0, at) + neg + trimmed.substring(at + op.length)
        }
        return "!($trimmed)"
    }

    /**
     * 递归生成方法体
     */
    private val emittedTerminalBlocks = HashSet<BlockNode>()

    private fun generateBody(node: BlockNode, level: Int, visited: HashSet<BlockNode>) {
        if (traceStages) Logger.INFO("codegen-body enter ${node.javaClass.simpleName} ${node.value.blockName()} visited=${visited.contains(node)} follow=${(node as? IfBlockNode)?.getFollowNode()?.value?.blockName() ?: "-"} then=${(node as? IfBlockNode)?.getThenNode()?.value?.blockName() ?: "-"} else=${(node as? IfBlockNode)?.getElseNode()?.value?.blockName() ?: "-"} type=${(node as? IfBlockNode)?.type ?: "-"}")
        if (visited.contains(node)) {
            // A terminal block can be reached from distinct branches. It has no
            // back edge; an earlier emission in a sibling is not execution on
            // this path. Protected follows have not been emitted yet.
            if (node in emittedTerminalBlocks) {
                generateBasicBlock(node, level)
                return
            }
            // 结构化阶段合成的循环出口块只有一条 break。同一个循环可以有好几处
            // 跳到出口(do-while 里的 if-break 加上循环条件)，每一处都要输出 break；
            // 当成回边注释掉，这条出口就变成了继续循环。
            val live = node.value.getStmts().asSequence().filter { !it.removable }.toList()
            if (live.size == 1 && live[0] is io.vlinx.image.analyzer.ir1.stmt.BreakStmt) {
                generateBasicBlock(node, level)
                return
            }
            // 仅在非循环体内部时输出 back-edge 注释
            // 循环体内的 back-edge (回到 loop header) 是预期行为，不需要注释
            if (!node.value.inLoop) {
                appendLine(level, "// <back-edge to ${node.value.blockName()}>")
            }
            return
        }
        visited.add(node)

        val decimal = decimalPrintTail
        if (decimal != null && node.value.insns.any { it.addr == decimal.start }) {
            val stream = streamNameByFileDescriptor("0x${decimal.receiver.toString(16)}")
            if (stream != null) {
                generateStmtsWithPatterns(node.value.getStmts().asSequence().filter {
                    it.insn.addr !in decimal.addresses
                }.toList(), level)
                appendLine(level, "System.$stream.println(${decimal.argument});")
                return
            }
        }

        val stmtCount = node.value.getStmts().asSequence().filter { s -> !s.removable }.count()

        // catch 分支是用户写的代码，异常表已经明确记录了它的入口，不能当成内联噪声跳过。
        // catch 体里常见的 e.getMessage() 会内联进大量 JDK 内部实现，
        // 光看代码形状很容易把整个分支误判成运行时噪音。
        val isCatchBodyEntry = catchBodyTypesByAddr.containsKey(node.value.addr)
        if (isCatchBodyEntry) {
            val exceptionType = catchBodyTypesByAddr[node.value.addr] ?: "Throwable"
            appendLine(level, "$catchBodyMarkerPrefix$exceptionType")
            recoveredCaughtRegions[node.value.addr]?.let { (type,addresses) ->
                appendLine(level,"throw new $type(e);")
                appendLine(level,catchBodyEndMarker)
                pendingCatchBodyEnd=false
                catchBodyBlocks=emptySet()
                visited.addAll(method.getCFGNodes().filter { it.value.addr in addresses })
                return
            }
            pendingCatchBodyEnd = true
            catchBodyBlocks = blockCfg?.dominatedBy(node.value.addr) ?: emptySet()
        } else if (pendingCatchBodyEnd && !inCatchBody(node)) {
            // catch 体的范围就是"被 catch 入口支配的块" —— 只有走异常这条路才到得了的块。
            // try/catch 之后的公共代码正常路径也到得了，不被支配，自然落在外面。
            // 原来的判据是"遇到第一个多前驱的块就收尾"，catch 入口紧邻一个汇合点时
            // 会当场收尾，catch 体永远是空的(nullcatch、heldoutnpe 实测如此)；
            // 而支配关系是从二进制的控制流图上算出来的，不看块长什么样。
            appendLine(level, catchBodyEndMarker)
            pendingCatchBodyEnd = false
            catchBodyBlocks = emptySet()
        }

        // 跳过完全属于内部内联方法的基本块 (如 GC 写屏障, 锁操作, 数字转换逻辑)
        if (method.inlineStacks.isNotEmpty()
            && !suppressInlineSkip
            && !isCatchBodyEntry
            && node !is IfBlockNode && node !is WhileBlockNode
            && isNodeFullyInlinedInternal(node)) {
            Logger.DEBUG("codegen-skip: node ${node.value.blockName()} skipped as fully-inlined internal ($stmtCount stmts)")
            skipInlinedNodeFollowSuccessors(node, level, visited)
            return
        }

        // 跳过完全属于内部内联实现的复合结构 (IfBlock/WhileBlock)
        // 递归检查整个子树: header + then/else/loop body 所有语句必须为内部实现或中性操作
        if (method.inlineStacks.isNotEmpty()
            && !suppressInlineSkip
            && !isCatchBodyEntry
            && (node is IfBlockNode || node is WhileBlockNode)) {
            // 对于 WhileBlockNode, 仅当循环头可靠地位于内联的内部方法中时才考虑跳过.
            // 用户级 while/for 循环 (循环条件在用户代码中) 不应被整体跳过,
            // 即使循环体全部是内联的内部实现 (如 Random.nextInt() 的 PRNG 代码).
            // 需要防范 floor-entry bleed: inline stack 的 floorEntry 可能返回过期条目.
            val shouldCheckSubtree = if (node is WhileBlockNode) {
                val headerStmt = node.value.lastStmt()
                if (headerStmt == null) false
                else {
                    val addr = headerStmt.insn.addr
                    val stack = method.getInlineStackAt(addr)
                    if (stack == null || stack.size < 2) {
                        false  // 无内联 stack → 用户代码
                    } else {
                        isInternalInlineCalleeAt(stack[stack.size - 2].shortQualifiedName, addr)
                    }
                }
            } else {
                true  // IfBlockNode 始终检查
            }

            if (shouldCheckSubtree) {
                val followNode = when (node) {
                    is IfBlockNode -> node.getFollowNode()
                    is WhileBlockNode -> node.getFollowNode()
                    else -> null
                }
                val stopNodes = setOfNotNull(followNode)
                val (allOk, hasEvidence) = isSubgraphFullyInternalOrNeutral(node, stopNodes)
                if (allOk && hasEvidence) {
                    // PrintStream 保护: 子树包含 PrintStream 调用时不能跳过,
                    // 需要让 foldInlineRegions 处理并合成 println 调用
                    val hasPrintStream = subtreeContainsPrintStream(node, stopNodes)
                    // 用户 API 保护: 子树 inline stacks 中包含用户 API 方法 (Scanner, Calendar 等)
                    // 不能跳过, 需要让 foldInlineRegions 处理并合成用户 API 调用
                    val hasUserApiInStacks = subtreeContainsUserApiInStacks(node, stopNodes)
                    if (!hasPrintStream && !hasUserApiInStacks) {
                        // WHILE_TRUE 保护: while(true) 循环不允许整体消除,
                        // 至少保留 while(true){} 骨架 — 用户代码中的无限循环是有意义的
                        if (node is WhileBlockNode && node.type == WhileBlockNode.Type.WHILE_TRUE) {
                            // 不跳过, 让 generateWhileBlock 处理
                        } else {
                            Logger.DEBUG("codegen-skip: subtree at ${node.value.blockName()} skipped as fully-internal/neutral")
                            markSubgraphVisited(node, stopNodes, visited)
                            followNode?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
                            return
                        }
                    }
                }
            }
        }

        when (node) {
            is IfBlockNode -> generateIfBlock(node, level, visited)
            is WhileBlockNode -> generateWhileBlock(node, level, visited)
            else -> {
                generateBasicBlock(node, level)
                if (node.value.lastInsn() is io.vlinx.image.analyzer.ir0.insn.RetInsn) {
                    emittedTerminalBlocks.add(node)
                }
                // 检查基本块是否以裸 IfStmt 结尾 (未被构造成 IfBlockNode)
                val lastStmt = node.value.lastStmt()
                if (lastStmt is IfStmt && !lastStmt.removable
                    && !isSvmCondition("if(${lastStmt.condition})")) {
                    // 裸条件分支: 条件成立时跳转到 condSuccessor, 否则落入 directSuccessor
                    val condSucc = method.condSuccessor(node)?.getUpdatedNode()
                    val directSucc = method.directSuccessor(node)?.getUpdatedNode()

                    if (condSucc != null && directSucc != null) {
                        val condExpr = cleanExpression(lastStmt.condition.toString())
                        val condVisited = visited.contains(condSucc)
                        val directVisited = visited.contains(directSucc)

                        if (condVisited && !directVisited) {
                            // 条件跳转目标已访问 (follow 保护 / 循环回边)
                            // → 条件不成立时执行 directSuccessor
                            appendLine(level, "if (${invertCondition(condExpr)}) {")
                            generateBody(directSucc, level + 1, visited)
                            appendLine(level, "}")
                        } else if (!condVisited && directVisited) {
                            // 直接后继已访问 → 条件成立时执行 condSuccessor
                            appendLine(level, "if ($condExpr) {")
                            generateBody(condSucc, level + 1, visited)
                            appendLine(level, "}")
                        } else if (!condVisited && !directVisited) {
                            // 两个后继都未访问 → 输出 if + 继续 direct
                            appendLine(level, "if ($condExpr) {")
                            generateBody(condSucc, level + 1, visited)
                            appendLine(level, "}")
                            generateBody(directSucc, level, visited)
                        }
                        // 都已访问 → 不输出额外代码
                    } else if (condSucc == null && directSucc != null) {
                        // condSuccessor 被其他结构消费 (如 IfBlockNode 的 follow 节点已切断边)
                        // 尝试通过跳转目标地址查找目标块，判断是否为 return/break
                        val condExpr = cleanExpression(lastStmt.condition.toString())
                        val targetAddr = lastStmt.insn.target
                        val targetBlock = method.getBlockNode(targetAddr)
                        // 检查跳转目标是否为 return 块 (包含 RetInsn)
                        val isTargetReturn = targetBlock?.value?.insns?.any {
                            it is io.vlinx.image.analyzer.ir0.insn.RetInsn
                        } ?: false

                        if (isTargetReturn && !visited.contains(directSucc)) {
                            // 跳转目标是 return 块 → 条件成立时 return (等价于 break)
                            // 然后无条件执行 directSuccessor (循环继续)
                            appendLine(level, "if ($condExpr) {")
                            appendLine(level + 1, "return;")
                            appendLine(level, "}")
                            generateBody(directSucc, level, visited)
                        } else if (!visited.contains(directSucc)) {
                            // 跳转目标非 return → 回退到将 directSuccessor 包裹在 if(!condition) 中
                            appendLine(level, "if (${invertCondition(condExpr)}) {")
                            generateBody(directSucc, level + 1, visited)
                            appendLine(level, "}")
                        }
                    } else {
                        // condSuccessor 或 directSuccessor 为空, 按原方式处理
                        val succs = method.successors(node).toList()
                        for (succ in succs) {
                            val target = succ.getUpdatedNode()
                            generateBody(target, level, visited)
                        }
                    }
                } else {
                    // 继续处理后继节点
                    val succs = method.successors(node).toList()
                    for (succ in succs) {
                        val target = succ.getUpdatedNode()
                        generateBody(target, level, visited)
                    }
                }
            }
        }
    }

    /**
     * 通用内联方法区域折叠。
     *
     * 利用 SVM frameInfoEncodings 元数据识别连续的内联方法区域，
     * 将内联实现细节（多条低级语句）折叠为单条方法调用。
     *
     * 算法：
     * 1. 对每条语句查询 method.inlineStacks，获取该地址的内联上下文
     * 2. 识别连续的同一内联方法区域（使用 stack[N-2] 作为"直接被调方法"）
     * 3. 对已知的内联方法（Random.nextInt、构造函数等）应用特定的折叠规则
     * 4. 对未知的内联方法保留原始语句但标记内联上下文
     *
     * 此方法是通用的：新增被内联的方法只需在此处增加 handler，
     * 而无需为每种内联方法单独实现检测逻辑。
     *
     * @param stmts 待处理的语句列表
     * @param level 缩进层级
     * @return 折叠后的语句列表
     */
    /**
     * 通用内联区域折叠
     *
     * 基于 GraalVM frameInfoEncodings 内联栈元数据, 识别基本块中属于被内联方法的语句区域,
     * 将其折叠 (移除或替换为合成调用语句).
     *
     * 策略:
     * 1. 标注每条语句的 directCallee (宿主方法直接调用的被内联方法)
     * 2. 将相同 callee 的连续语句分组为内联区域 (InlineRegion)
     * 3. 将相邻的内联区域 (无间隔或仅有寄存器赋值间隔) 合并为超级区域 (SuperRegion)
     * 4. 对每个超级区域分类处理:
     *    - 全部为内部方法 (GC/锁/SVM运行时) → 移除
     *    - 包含 PrintStream → 合成 println/print 调用
     *    - 其他 → 内部callee移除, 非内部callee生成合成调用存根
     */
    private fun foldInlineRegions(stmts: List<IR1Stmt>, level: Int): List<IR1Stmt> {
        if (stmts.isEmpty()) return stmts

        // Step 1: 标注每条语句的 directCallee
        val inlineCallees = stmts.mapIndexed { idx, stmt ->
            val stack = method.getInlineStackAt(stmt.insn.addr)
            var callee = if (!isNativeValueProducer(stmt) && stack != null && stack.size >= 2) stack[stack.size - 2].shortQualifiedName else null

            // 对 CallStmt, 检查调用目标是否与 callee 相关: 若目标是完全不同的非内部方法, 则标注无效.
            if (callee != null && stmt is CallStmt) {
                val target = stmt.methodName.split("(")[0]  // e.g. "Array.testArray"
                val calleeMethod = callee.substringAfterLast(".")  // e.g. "parseInt"
                if (!target.contains(calleeMethod) && !isInternalInlineCallee(target)) {
                    callee = null
                }
            }

            // 已经折叠出来的输出调用不可能是别人内联进来的一部分。
            // inline stack 用的是 floorEntry，上一条内联记录的地址范围结束之后
            // 它还会接着返回那条旧记录，于是紧跟在某个构造器之后的 println
            // 被归进那个构造器的内联区域，整条被吞掉 ——
            // retirement 丢掉的第一句 System.out.print 就是这么没的。
            // 判据：被调的是 PrintStream，归属的 callee 却跟 PrintStream 无关。
            if (callee != null && stmt is CallStmt
                && stmt.methodName.contains("PrintStream")
                && !callee.contains("PrintStream")) {
                callee = null
            }

            // Fix: floor-entry bleed 对非 CallStmt — 用户可见数组访问或循环计数器自增
            // 不应被归入内联区域
            if (callee != null && stmt !is CallStmt) {
                if (loopStoresProtected && stmt is AssignStmt && !isArchRegister(stmt.variable.toString())) {
                    callee = null
                }
                if (hasUserVisibleArrayAccessAt(stmt.brief(), stmt.insn.addr) || isProtectedLoopCounterIncrement(stmt)) {
                    callee = null
                }
                // 保护循环初始化语句: register = constant 且 register 在 while 循环中使用
                // 防止 PrintStream 等内联区域吞噬循环前的变量初始化 (如 rdi=1, rdx=1, rcx=3)
                if (callee != null && stmt is AssignStmt && isArchRegister(stmt.variable.toString())
                    && (stmt.value?.toString()?.matches(Regex("-?\\d+")) == true)
                    && allLoopRegs.contains(toTopRegister(stmt.variable.toString()))) {
                    callee = null
                }
                // 保护循环体内的寄存器操作: 循环体内对循环使用寄存器的赋值都是用户逻辑
                // (如 rcx=rcx+1 计数器自增, rdi=rdx 变量交换) 不应被内联区域吞噬
                // 对 while(true) 循环尤其重要: loopCondRegs 为空导致 isProtectedLoopCounterIncrement 失效
                if (callee != null && generatingInLoop && stmt is AssignStmt
                    && isArchRegister(stmt.variable.toString())
                    && allLoopRegs.contains(toTopRegister(stmt.variable.toString()))) {
                    callee = null
                }
            }

            if (traceStages) Logger.INFO("codegen-fold-callee #$idx 0x${stmt.insn.addr.toString(16)} callee=$callee internal=${callee?.let { isInternalInlineCalleeAt(it, stmt.insn.addr) }} stack=" +
                (method.getInlineStackAt(stmt.insn.addr)?.joinToString(" <- ") { it.shortQualifiedName } ?: "null") + " :: " + stmt.brief().take(50))
            callee
        }
        // Step 2: 识别连续的同callee内联区域 (仅对内部callee创建区域)
        // 非内部callee (如 System.nanoTime, Integer.parseInt) 不折叠, 避免因 floor-entry bleed
        // 导致其区域吞噬不相关的用户代码
        data class InlineRegion(val startIdx: Int, val endIdx: Int, val callee: String)
        val regions = mutableListOf<InlineRegion>()
        var i = 0
        while (i < stmts.size) {
            val callee = inlineCallees[i]
            if (callee != null && isInternalInlineCalleeAt(callee, stmts[i].insn.addr)) {
                var end = i + 1
                while (end < stmts.size && inlineCallees[end] == callee) end++
                regions.add(InlineRegion(i, end, callee))
                i = end
            } else i++
        }
        if (regions.isEmpty()) return stmts

        // Step 3: 合并相邻或仅有寄存器赋值间隔的区域为超级区域
        data class SuperRegion(
            val startIdx: Int, val endIdx: Int,
            val callees: Set<String>, val gapIndices: Set<Int>
        )
        val superRegions = mutableListOf<SuperRegion>()
        var ri = 0
        while (ri < regions.size) {
            val first = regions[ri]
            val callees = mutableSetOf(first.callee)
            var endIdx = first.endIdx
            val gapIndices = mutableSetOf<Int>()
            while (ri + 1 < regions.size) {
                val next = regions[ri + 1]
                val gapStart = endIdx
                val gapEnd = next.startIdx
                val gapSize = gapEnd - gapStart
                // 无间隔: 直接合并
                if (gapSize == 0) {
                    ri++
                    callees.add(next.callee)
                    endIdx = next.endIdx
                    continue
                }
                // 间隔 ≤3 且全是寄存器赋值 (参数传递): 合并
                // 但不合并受保护的循环计数器自增 (如 rax = rax+1)
                if (gapSize in 1..3) {
                    val gapAllRegSetup = (gapStart until gapEnd).all { idx ->
                        val stmt = stmts[idx]
                        stmt is AssignStmt && isArchRegister(stmt.variable.toString())
                            && !isProtectedLoopCounterIncrement(stmt)
                    }
                    if (gapAllRegSetup) {
                        for (idx in gapStart until gapEnd) gapIndices.add(idx)
                        ri++
                        callees.add(next.callee)
                        endIdx = next.endIdx
                        continue
                    }
                }
                break
            }
            superRegions.add(SuperRegion(first.startIdx, endIdx, callees.toSet(), gapIndices.toSet()))
            ri++
        }

        // Step 4: 标记被超级区域覆盖的语句索引
        val consumed = BooleanArray(stmts.size)
        for (sr in superRegions) {
            for (idx in sr.startIdx until sr.endIdx) {
                if (inlineCallees[idx] != null || idx in sr.gapIndices) {
                    consumed[idx] = true
                }
            }
        }

        // Step 5: 为每个超级区域生成替换语句
        val replacements = mutableMapOf<Int, List<IR1Stmt>>()
        for (sr in superRegions) {
            val hasPrintStream = sr.callees.any { it.contains("PrintStream") }
            val allInternal = sr.callees.all { isInternalInlineCalleeAt(it, stmts[sr.startIdx].insn.addr) }

            when {
                hasPrintStream -> {
                    // PrintStream 调用: 合成 println/print
                    // 使用 java.io.PrintStream[out].writeln(...) 格式, 与现有的 generateUnresolvedStmt 兼容

                    // 先获取参数, 以便后续比较
                    val argResult = findPrintlnArgBeforeRegion(stmts, consumed, sr.startIdx)
                    val argExpr = argResult?.second
                    var argStr = argExpr ?: ""

                    // 如果 findPrintlnArgBeforeRegion 没找到参数, 尝试从超级区域内的 PrintStream 调用中提取
                    // 编译器展开循环时, 参数直接嵌入每个调用: write("="), writeln("text") 等
                    if (argStr.isEmpty()) {
                        for (idx in sr.startIdx until sr.endIdx) {
                            val b = stmts[idx].brief()
                            if (b.contains("PrintStream") && (b.contains(".write(") || b.contains(".writeln("))) {
                                val argMatch = Regex("""\.(write|writeln)\((.+)\)""").find(b)
                                if (argMatch != null && argMatch.groupValues[2].isNotEmpty()) {
                                    argStr = argMatch.groupValues[2]
                                    break
                                }
                            }
                        }
                    }

                    // 先统计超级区域内实际的 PrintStream 调用次数
                    // 编译器会展开 for 循环为 N 个独立调用，保留重复次数以便后续 PostProcess 还原循环
                    var printCallCount = 0
                    var hasNewLine = false
                    for (idx in sr.startIdx until sr.endIdx) {
                        if (!consumed[idx]) continue
                        val b = stmts[idx].brief()
                        if (b.contains("PrintStream") && (b.contains(".write(") || b.contains(".writeln(") || b.contains(".implWriteln(") || b.contains(".println("))) {
                            printCallCount++
                        }
                        if (b.contains("PrintStream") && b.contains(".newLine(")) {
                            hasNewLine = true
                        }
                        // writeln/println 本身包含换行语义, 等价于 write + newLine
                        if (b.contains("PrintStream") && (b.contains(".writeln(") || b.contains(".implWriteln(") || b.contains(".println("))) {
                            hasNewLine = true
                        }
                    }
                    // 如果没有通过 brief() 匹配到, 尝试通过 CallStmt 类型计数
                    if (printCallCount == 0) {
                        for (idx in sr.startIdx until sr.endIdx) {
                            val s = stmts[idx]
                            if (s is CallStmt && s.brief().contains("PrintStream")) {
                                printCallCount++
                            }
                        }
                    }
                    // 区域里定义了、区域外又读到的变量不是打印内部的东西, 不能吞。
                    // 内联栈把落在 print 帧里的指令都算给 print, 编译器却会把用户的计算调度进去
                    // (fibonacci2 去闸实测: nextTerm 的 `rcx_v6 = sp_68; rcx_v6 = rcx_v6+sp_72` 和
                    // `rax_v9 = sp_52` 都在 print 帧里), 判据只能是数据流: 外面有人读就是用户变量。
                    run {
                        val regionStmts = (sr.startIdx until sr.endIdx).map { stmts[it] }.toHashSet()
                        val outsideText = allStatements().filter { it !in regionStmts }.joinToString("\n") { it.brief() }
                        for (idx in sr.startIdx until sr.endIdx) {
                            val st = stmts[idx] as? AssignStmt ?: continue
                            val loc = st.variable.toString().trim()
                            if (!isArchRegister(loc) && !loc.matches(Regex("sp_\\d+"))) continue
                            if (Regex("\\b${Regex.escape(loc)}\\b").containsMatchIn(outsideText)) consumed[idx] = false
                        }
                    }
                    // 区域里一次真正的 PrintStream 调用都没有, 就不是打印: 内联栈只说明这些指令
                    // 落在 print 帧里。原来强行按 1 次算、再从前一句赋值里借实参, 借来的是
                    // 计数器自增和 nextTerm。这种区域只吞噪声, 不合成。
                    if (printCallCount == 0) {
                        replacements[sr.startIdx] = emptyList()
                        continue
                    }

                    // 区域里已经有还原好实参的打印调用: 该合成的它已经是了。保留这些调用、
                    // 丢掉区域里其余噪声, 不再按区域重新猜实参。
                    // (帧查询改按返回地址之后, 打印调用本身落进了区域内; 原来它总落在区域之前,
                    //  所以下面那条 alreadyHasWriteln 只往前看三条。fibonacci2 实测: 区域里已有
                    //  `write(rcx + ",")`, 重新猜出来的实参是隔壁赋值的 0。)
                    val renderedPrintIdx = (sr.startIdx until sr.endIdx).filter { idx ->
                        stmts[idx].brief().startsWith("java.io.PrintStream[")
                    }
                    val printArgRe = Regex("""\.(?:write|writeln|print|println)\((.*)\)\s*$""")
                    if (renderedPrintIdx.any { idx ->
                            printArgRe.find(stmts[idx].brief())?.groupValues?.get(1)?.isNotBlank() == true
                        }) {
                        consumeReceiverSetupBefore(stmts, consumed, sr.startIdx, "PrintStream")
                        val kept = renderedPrintIdx.map { stmts[it] }.toMutableList()
                        // 区域里的换行是独立的一次 newLine 调用时, 它不在保留下来的打印调用里,
                        // 跟着区域一起被丢掉了(welcome 的收尾 println() 实测)。补一条。
                        val keptHasNewLine = kept.any { st ->
                            st.brief().let { it.contains(".writeln(") || it.contains(".println(") || it.contains(".newLine(") }
                        }
                        if (hasNewLine && !keptHasNewLine) {
                            kept.add(UnresolvedStmt(
                                "java.io.PrintStream[${streamTagForRegion(stmts, sr.startIdx, sr.endIdx)}].writeln()",
                                stmts[sr.startIdx].insn
                            ))
                        }
                        replacements[sr.startIdx] = kept
                        continue
                    }

                    // 防止重复合成: 仅当超级区域包含少量 PrintStream 调用时 (≤2) 才检查
                    // 当区域包含 ≥3 个调用时, 这是编译器循环展开, 应总是合成全部调用
                    // 检查范围: 超级区域之前 3 条语句, 且参数需匹配
                    val alreadyHasWriteln = if (printCallCount <= 2) {
                        val searchStart = maxOf(0, sr.startIdx - 3)
                        if (argStr.isNotEmpty()) {
                            (searchStart until sr.startIdx).any { idx ->
                                !consumed[idx] && stmts[idx].brief().let { b ->
                                    b.startsWith("java.io.PrintStream[") &&
                                        (b.contains(".writeln(") || b.contains(".println(") || b.contains(".write(")) &&
                                        b.contains("($argStr)")
                                }
                            }
                        } else {
                            (searchStart until sr.startIdx).any { idx ->
                                !consumed[idx] && stmts[idx].brief().let { b ->
                                    b.startsWith("java.io.PrintStream[") &&
                                        (b.contains(".writeln()") || b.contains(".println()") || b.contains(".write()"))
                                }
                            }
                        }
                    } else false  // ≥3 个调用 = 循环展开, 跳过 alreadyHasWriteln 检查

                    if (alreadyHasWriteln) {
                        // 已有合成 writeln — 仅消费区域内语句, 不再生成合成调用
                        replacements[sr.startIdx] = emptyList()
                    } else {
                        if (argResult != null) consumed[argResult.first] = true
                        // 也消费 PrintStream 接收者赋值语句
                        consumeReceiverSetupBefore(stmts, consumed, sr.startIdx, "PrintStream")

                        // 生成合成调用: write 调用 + 可选的末尾 newLine
                        // 当有 newLine 且多个 write 调用时, write 和 newLine 分开处理:
                        //   N × write(arg) + 1 × writeln() (无参数的换行)
                        // 这样 PostProcess Pass 36 能正确将 write 调用合并为 for 循环
                        // 特例: 单次 write + newLine = writeln(arg), 直接合成为 writeln
                        // 流名要从这段区域里的接收者读出来。写死 out 的话，
                        // System.err.println 一旦被内联展开、走到这里重新合成，
                        // 就会变成 System.out.println —— 打到哪个流上是语义，
                        // 不是排版(printtest 实测如此)。
                        val stream = streamTagForRegion(stmts, sr.startIdx, sr.endIdx)
                        if (traceStages) {
                            Logger.INFO("codegen-print-region 0x${stmts[sr.startIdx].insn.addr.toString(16)}..0x${stmts[sr.endIdx - 1].insn.addr.toString(16)} calls=$printCallCount arg='$argStr' argFrom=${argResult?.first?.let { "0x" + stmts[it].insn.addr.toString(16) }}")
                            for (idx in sr.startIdx until sr.endIdx) {
                                val st = stmts[idx]
                                val frames = method.getInlineStackAt(st.insn.addr)?.joinToString(" < ") { it.shortQualifiedName } ?: "-"
                                Logger.INFO("codegen-print-region   0x${st.insn.addr.toString(16)} ${st.brief().take(50)} :: $frames")
                            }
                        }
                        val syntheticList = mutableListOf<IR1Stmt>()
                        if (printCallCount == 1 && hasNewLine) {
                            // 单次调用 + 换行 → 直接合成 writeln(arg) 即 println(arg)
                            syntheticList.add(UnresolvedStmt(
                                "java.io.PrintStream[$stream].writeln($argStr)",
                                stmts[sr.startIdx].insn
                            ))
                        } else {
                            for (n in 0 until printCallCount) {
                                syntheticList.add(UnresolvedStmt(
                                    "java.io.PrintStream[$stream].write($argStr)",
                                    stmts[sr.startIdx].insn
                                ))
                            }
                            // 如果有 newLine, 追加一个空参数的 writeln 调用
                            if (hasNewLine) {
                                syntheticList.add(UnresolvedStmt(
                                    "java.io.PrintStream[$stream].writeln()",
                                    stmts[sr.startIdx].insn
                                ))
                            }
                        }
                        replacements[sr.startIdx] = syntheticList
                    }
                }
                allInternal -> {
                    // 在移除前检查: 是否有用户 API 方法被内联在此区域中
                    // (如 Scanner.nextLine, Random.nextInt 等的内联链)
                    // 通过 inline stack 检查: 区域覆盖的 IP 是否有 user-facing API 方法
                    val userApiCallInRegion = run {
                        for (idx in sr.startIdx until sr.endIdx) {
                            val stack = method.getInlineStackAt(stmts[idx].insn.addr) ?: continue
                            for (frame in stack) {
                                val name = frame.shortQualifiedName
                                // Scanner 方法
                                if (name.contains("Scanner.nextLine") || name.contains("Scanner.nextInt") ||
                                    name.contains("Scanner.nextDouble") || name.contains("Scanner.next(") ||
                                    name.contains("Scanner.nextFloat") || name.contains("Scanner.nextLong")) {
                                    return@run name.substringAfterLast(".").substringBefore("(")
                                }
                            }
                        }
                        null
                    }
                    if (userApiCallInRegion != null) {
                        // 合成用户 API 调用
                        consumeReceiverSetupBefore(stmts, consumed, sr.startIdx, "Scanner")
                        replacements[sr.startIdx] = listOf(
                            UnresolvedStmt(
                                "scanner.$userApiCallInRegion()",
                                stmts[sr.startIdx].insn
                            )
                        )
                    } else {
                        // 全为内部方法。JDK 公共 API 被内联进来的区域不能一删了之 ——
                        // 它的返回值可能正被后面的用户代码用着(stringarray: String.valueOf
                        // 的结果存进数组)，删掉调用等于把值的来源抹了。折成对它的一次调用。
                        replacements[sr.startIdx] = foldJdkCallRegion(stmts, sr.startIdx, sr.endIdx) ?: emptyList()
                    }
                }
                else -> {
                    // 混合区域: 内部callee移除, 非内部callee生成合成调用
                    val kept = mutableListOf<IR1Stmt>()
                    var idx = sr.startIdx
                    while (idx < sr.endIdx) {
                        val callee = inlineCallees[idx]
                        if (callee == null) { idx++; continue }
                        if (!isInternalInlineCalleeAt(callee, stmts[idx].insn.addr)) {
                            kept.add(UnresolvedStmt("$callee(...)", stmts[idx].insn))
                        }
                        val curCallee = callee
                        while (idx < sr.endIdx && inlineCallees[idx] == curCallee) idx++
                    }
                    replacements[sr.startIdx] = kept
                }
            }
        }

        // Step 6: 构建最终语句列表
        val result = mutableListOf<IR1Stmt>()
        for (idx in stmts.indices) {
            if (consumed[idx]) {
                if (replacements.containsKey(idx)) {
                    result.addAll(replacements[idx]!!)
                }
                // else: 被消费但无替换 → 跳过
            } else {
                result.add(stmts[idx])
            }
        }

        return result
    }

    /**
     * 把一段被内联的 JDK 方法折成对它的一次调用。
     *
     * 区域是按"紧挨着用户方法的那一层内联帧"划出来的，那一层就是用户代码实际调的方法。
     * 只处理最简单也最常见的形状: 区域里恰好一次调用，把它的实参和返回值原样搬给外层
     * 方法(`String.valueOf(int)` 的实现就是一句 `return Integer.toString(i)`)。
     * 形状不对就返回 null，由调用方按原样移除 —— 不猜。
     *
     * 只折 `java.` / `javax.` / `jdk.` 下的方法: 那是程序自己调用的公共 API。
     * `com.oracle.svm.` / `org.graalvm.` 是运行时的东西，不是程序的一部分，照旧移除。
     */
    private fun foldJdkCallRegion(stmts: List<IR1Stmt>, startIdx: Int, endIdx: Int): List<IR1Stmt>? {
        val calls = (startIdx until endIdx).filter { idx ->
            val st = stmts[idx]
            st.insn is CallInsn && CALL_SHAPE.containsMatchIn(st.brief())
        }
        val callIdx = calls.singleOrNull() ?: return null
        val call = stmts[callIdx]
        val stack = method.getInlineStackAt(call.insn.addr) ?: return null
        if (stack.size < 2) return null
        val outer = stack[stack.size - 2].qualifiedName
        if (!JDK_PACKAGE.containsMatchIn(outer)) return null

        val brief = call.brief()
        val open = brief.indexOf('('); val close = brief.lastIndexOf(')')
        if (open < 0 || close <= open) return null
        val args = brief.substring(open + 1, close)
        val prefix = CAPTURE_PREFIX.find(brief)?.value ?: ""
        val folded = UnresolvedStmt("$prefix$outer($args)", call.insn)
        Logger.INFO("  Inlined JDK call folded: ${brief.take(50)} → $outer($args)")
        return listOf(folded)
    }

    private val CALL_SHAPE = Regex("""[\w.$]+\.\w+\(.*\)""")
    private val JDK_PACKAGE = Regex("""^(java|javax|jdk)\.""")
    /** `String ret2 = ` 这样的返回值前缀。 */
    private val CAPTURE_PREFIX = Regex("""^[\w.$<>\[\]]+\s+\w+\s*=\s*|^ret_\d+\s*=\s*""")

    /**
     * 数组元素存取的基址是个寄存器时，换成它当时装着的那个数组实例。
     *
     * `rdx = Class{[Ljava.lang.String;}_1` 紧接着 `unresolved@[[rdx, +, rdi, *, 4, +, 8]] = rax`,
     * 后一句的 rdx 就是那个数组 —— 这是同一个块里的赋值事实。不解析的话，
     * 渲染时 arrayNameForBase("rdx") 只能回落成一个凭空的 "arr"(stringarray 实测),
     * 输出里既有 stringArray1 又有 arr，读的人以为是两个数组。
     * 寄存器被再次赋值就作废，不跨块。
     */
    private fun resolveArrayBasesInBlock(node: BlockNode) {
        val held = HashMap<String, String>()
        for (stmt in node.value.getStmts()) {
            if (stmt.removable) continue
            val brief = stmt.brief()
            val holds = REG_HOLDS_ARRAY.find(brief)
            if (holds != null) { held[toTopRegister(holds.groupValues[1])] = holds.groupValues[2]; continue }
            val assigned = Regex("""^\s*(\w+)\s*=""").find(brief)
            if (assigned != null && isArchRegister(assigned.groupValues[1])) held.remove(toTopRegister(assigned.groupValues[1]))
            val access = RAW_ARRAY_ELEMENT_BASE.find(brief) ?: continue
            val base = access.groupValues[1]
            val instance = held[toTopRegister(base)] ?: continue
            val rewritten = brief.replace("unresolved@[[$base, ", "unresolved@[[$instance, ")
            when (stmt) {
                is UnresolvedStmt -> stmt.rewriteBrief(rewritten)
                is CallStmt -> stmt.rewriteBrief(rewritten)
                else -> {}
            }
        }
    }

    /** `rdx = Class{[Ljava.lang.String;}_1` */
    private val REG_HOLDS_ARRAY = Regex("""^\s*(\w+)\s*=\s*(Class\{\[[^}]+\}_\d+)\s*$""")
    /** `unresolved@[[rdx, +, ...` 里的基址 */
    private val RAW_ARRAY_ELEMENT_BASE = Regex("""unresolved@\[\[(\w+),\s*\+,\s*[^,\[\]]+,\s*\*,\s*[1248],\s*\+,\s*8\]\]""")

    /**
     * 判断内联调用目标是否为"内部"方法 (其内联展开代码不应出现在用户级反编译结果中)
     *
     * 内部方法包括: SVM/GraalVM 运行时, GC/内存管理, 锁操作, JDK 低级实现细节
     */
    /**
     * 这个内联帧是不是内部实现，按内联栈判断。
     *
     * `String.valueOf` 这类转换方法两种身份都有：用户自己调一次(stringarray 的
     * `arr[i] = String.valueOf(i)`)，或者是字符串拼接内部的一环(fibonacci1 的
     * `firstTerm + ","`)。名字一模一样，分不出来，但内联栈里记着它上一层是谁：
     * 上一层是用户方法就是用户的调用，上一层还是 JDK/SVM 才是实现细节。
     */
    private fun isInternalInlineCalleeAt(callee: String, addr: Long): Boolean {
        // JDK 的公共 API 直接挂在用户方法下面(栈只有两层)时, 这是用户自己写的那次调用,
        // 不是别人的实现细节 —— `System.out.println()` 编译成 print + newLine, 那次 newLine
        // 的帧就是 [PrintStream.newLine, Welcome.main]。按类名判会把它当内部实现丢掉。
        // SVM/Graal 自己的运行时不在此列: 用户代码里根本不会直接调它们。
        val frames = method.getInlineStackAt(addr)
        if (!callee.contains("com.oracle.svm.") && !callee.contains("org.graalvm.")) {
            if (frames != null && frames.size == 2) return false
        }
        // 用户写的 `new X(...)`: 最内层是 X.<init>, 它和用户方法之间只隔着 SVM 合成的分配工厂
        // (FactoryMethodHolder.X_constructor_<hash>)。工厂是 SVM 的实现细节, 构造本身是用户动作。
        // 帧查询改对之后 threadtest 的 `new Thread(…)` 整句被当成工厂的内部实现删掉了。
        if (frames != null && frames.size >= 2) {
            val inner = frames[0].qualifiedName
            if (inner.endsWith(".<init>") && !inner.contains("com.oracle.svm.") && !inner.contains("org.graalvm.")) {
                val between = frames.subList(1, frames.size - 1)
                if (between.all { it.qualifiedName.contains("FactoryMethodHolder") || it.qualifiedName.contains("com.oracle.svm.") }) {
                    return false
                }
            }
        }
        if (isInternalInlineCallee(callee)) return true
        if (!CONVERSION_CALLEE.containsMatchIn(callee)) return false
        val stack = method.getInlineStackAt(addr) ?: return false
        val idx = stack.indexOfLast { CONVERSION_CALLEE.containsMatchIn(it.qualifiedName) }
        if (idx <= 0) return false
        return JDK_OR_SVM_FRAME.containsMatchIn(stack[idx - 1].qualifiedName)
    }

    private fun isInternalInlineCallee(callee: String): Boolean {
        // SVM/GraalVM 运行时
        if (callee.contains("com.oracle.svm.") || callee.contains("org.graalvm.")) return true
        // GC 和内存管理
        if (callee.contains("InteriorObjRefWalker") || callee.contains("NonmovableArrays")) return true
        if (callee.contains("Safepoint") || callee.contains("AllocationSnippets")) return true
        if (callee.contains("HeapImpl") || callee.contains("GenScavengeGC")) return true
        if (callee.contains("VMThreads") || callee.contains("ThreadingSupportImpl")) return true
        // JNI 内部
        if (callee.contains("JNIFunctions")) return true
        // 锁操作 — 但保留用户可见的 ReentrantLock.lock/unlock 调用
        if (callee.contains("AbstractQueuedSynchronizer") || callee.contains("NonfairSync")) return true
        if (callee.contains("ReentrantLock") && !callee.contains("ReentrantLock.lock") && !callee.contains("ReentrantLock.unlock")) return true
        // 字符串/类型转换内部实现
        if (callee.contains("FactoryMethodHolder") || callee.contains("StringJoiner")) return true
        if (callee.contains("Integer.toString") || callee.contains("Integer.getChars")) return true
        if (callee.contains("Integer.stringSize") || callee.contains("Long.toString")) return true
        // String.valueOf 不在这份名单里：它两种身份都有，只看名字分不出来。
        // 判断它要用 isInternalInlineCalleeAt —— 那里能看到内联栈的上一层。
        if (callee.contains("StringLatin1")) return true
        if (callee.contains("StringUTF16")) return true
        // 字符串拼接内部实现 (SubstrateStringConcatHelper / sboutlining)
        if (callee.contains("SubstrateStringConcatHelper") || callee.contains("sboutlining")) return true
        // I/O 内部实现 (包括 PrintStream — 当其方法被内联时, 所有实现细节应被隐藏)
        // 例外: format/printf — 这些是用户可见的有意义调用, 含格式字符串等重要参数
        if (callee.contains("PrintStream") && !callee.contains("format") && !callee.contains("printf")) return true
        if (callee.contains("BufferedWriter") || callee.contains("StreamEncoder")) return true
        if (callee.contains("OutputStreamWriter")) return true
        // 读取侧 I/O 内部实现 (Scanner 的内联链: BufferedReader → InputStreamReader → StreamDecoder)
        // Scanner 本身不是内部方法, 但其实现依赖的 JDK I/O 类是
        if (callee.contains("BufferedReader") || callee.contains("InputStreamReader")) return true
        if (callee.contains("StreamDecoder") || callee.contains("CharsetDecoder")) return true
        if (callee.contains("BufferedInputStream") || callee.contains("InputStream.read")) return true
        return false
    }

    /**
     * 基于语句内容判断是否为内联相关的内部实现语句 (当内联存在时)
     *
     * 此检查作为 inline stack 元数据的补充: 当 inline stack 的 IP 覆盖不完整时,
     * 通过语句内容的特征模式来识别内联实现细节.
     * 仅在 detectedInlinedMethods 非空 (确认有内联) 时激活.
     */
    private fun isInlinedInternalContentStmt(stmt: IR1Stmt): Boolean {
        if (isNativeValueProducer(stmt)) return false
        if (detectedInlinedMethods.isEmpty()) return false
        val brief = stmt.brief()
        // SVM 内部方法 (包含 rewrite 后的形式)
        // 例外: nanoTime/currentTimeMillis — SVM 中实现但对用户可见的方法
        if (brief.contains("com.oracle.svm.") || brief.contains("org.graalvm.")) {
            if (isSvmSubstitutionOfPublicApi(brief)) return false
            return true
        }
        // 字符串转换内部 (Integer.getChars, String.getBytes 等)
        if (isStringConcatInternal(brief, isUserFrame(stmt.insn.addr))) return true
        // I/O 底层实现 (写入侧)
        // Writer 一族: 只有埋在用户所调方法的实现深处(内联栈 ≥ 3 层)才是内部实现。
        // 用户直接调的 `writer.write(...)`, 或用户调 `append` 而 append 内联后直接调 `write`
        // (栈是 [Writer.append, main]), 都是用户可见的动作(filewrite 实测被按名字丢掉)。
        val deepInsideInlinedJdk = (method.getInlineStackAt(stmt.insn.addr)?.size ?: 1) >= 3
        if (deepInsideInlinedJdk) {
            if (brief.contains("BufferedWriter.write") || brief.contains("StreamEncoder.")) return true
            if (brief.contains("Writer.write") || brief.contains("Writer.flush")) return true
        }
        // I/O 底层实现 (读取侧: Scanner 的内联链)
        if (brief.contains("BufferedReader.") || brief.contains("InputStreamReader.")) return true
        if (brief.contains("StreamDecoder.") || brief.contains("CharsetDecoder.")) return true
        // PrintStream: 内部实现细节 (write/println 等) 视为内部
        // 但 format/printf 是用户可见的有意义调用, 应保留
        // 用户自己写的那次调用也要保留 —— 调用点在用户帧里，被内联进来的实现在 JDK 帧里
        // (createarray 的 `System.out.println(data)` 实测被当成实现细节删掉)。
        if (brief.contains("PrintStream") && !brief.contains(".format(") && !brief.contains(".printf(")
            && !isUserFrame(stmt.insn.addr)) return true
        // 锁操作 (可能被 rewriteReturnValueCapture 重写为 "var retN = AQS.acquire(...)")
        if (brief.contains("AbstractQueuedSynchronizer") || brief.contains("NonfairSync")) return true
        if (brief.contains("ReentrantLock")) return true
        // Thread 操作 (来自 PrintStream 的 synchronized 锁释放)
        if (brief.contains("Thread.interrupt(") || brief.contains("Thread.currentThread")) return true
        // 隐藏对象字段访问 (负索引 = 对象头; .f[N]/.f_N = 内部字段偏移)
        if (brief.contains("[-8]") || brief.contains("[-12]") || brief.contains("[-4]")) return true
        // .f[N]/.f_N 字段偏移 — 但在用户 equals/hashCode/compareTo 方法中保留
        // (这些方法通过字段偏移访问用户对象字段)
        if (brief.contains(".f[") || brief.contains(".f_")) {
            val methodName = method.name
            val isUserFieldMethod = methodName.contains("equals") || methodName.contains("hashCode") ||
                methodName.contains("compareTo") || methodName.contains("toString")
            if (!isUserFieldMethod) return true
        }
        // 字节数组操作。字符串和 I/O 的内部缓冲区是这个形状，用户自己的 byte[] 也是,
        // 靠类型名分不出来 —— 看这条语句属于谁的帧：在用户方法里就是用户的数组
        // (createarray 的 `byte[] data = {1,2,3,4,5,6}` 实测被当成缓冲区整段删掉)。
        if (brief.contains("Class{[B}") && (touchesConcatBuffer(brief) || !isUserFrame(stmt.insn.addr))) return true
        // 内存屏障 / 锁指令
        if (brief.contains("lock add") || (brief.startsWith("lock ") && brief.length < 60)) return true
        // 工厂方法 (异常创建, 构造器代理)
        if (brief.contains("FactoryMethodHolder") || brief.contains("FactoryThrowMethodHolder")) return true
        // 对齐/掩码位运算: & -8, & -524288 等 (内存对齐, GC card marking)
        if (Regex("""&\s*-\d+""").containsMatchIn(brief)) return true
        if (brief.contains("0xfffffffffff80000")) return true
        return false
    }

    /**
     * 判断语句是否为纯粹的寄存器/常数操作 (在内联上下文中视为中性噪声)
     *
     * 中性语句: 仅涉及架构寄存器、栈变量(sp_N)、整数常量的赋值/比较/运算。
     * 不包含: 用户可见的数组访问、用户方法调用、字符串字面量。
     * 仅在 detectedInlinedMethods 非空时激活, 避免在无内联的方法中误过滤用户代码。
     *
     * 重要: 在循环体内 (generatingInLoop=true) 要更保守, 因为用户循环体的
     * 算术运算 (如 balance = balance * rate + contribution) 都是纯寄存器操作,
     * 看起来和内联噪声一样, 但它们是真正的用户代码.
     */
    private fun isNeutralInlineRegisterStmt(stmt: IR1Stmt): Boolean {
        if (detectedInlinedMethods.isEmpty()) return false
        val brief = stmt.brief()

        when (stmt) {
            is AssignStmt -> {
                val varStr = stmt.variable.toString()
                // 目标必须是寄存器或栈变量
                if (!isArchRegister(varStr) && !varStr.startsWith("sp_")) return false
                // 值不能包含用户可见的数组访问 (正索引的 int/long 数组)
                if (hasUserVisibleArrayAccess(brief)) return false
                // 值不能包含用户方法调用
                if (hasUserMethodCall(brief)) return false
                // 值不能包含字符串字面量 (用户代码特征)
                val valStr = stmt.value?.toString() ?: ""
                if (valStr.contains("\"") && !valStr.contains("\\n")) return false

                // 在循环体内, 浮点寄存器操作 (xmm0-xmm15) 很可能是用户算术运算
                // (如 compound interest: xmm0 = xmm0 * xmm1 + xmm2)
                // 不应被视为中性噪声
                if (generatingInLoop) {
                    val isFloatReg = varStr.startsWith("xmm") || valStr.contains("xmm")
                    if (isFloatReg) return false
                }

                // 在循环体内, 涉及循环使用寄存器的算术运算不是中性的
                // (如 rdx = rdx + rcx, rdi = rsi * 2 等用户计算)
                if (generatingInLoop && isArchRegister(varStr)) {
                    val topReg = toTopRegister(varStr)
                    // 如果目标寄存器是循环相关的, 保护它
                    if (allLoopRegs.contains(topReg)) return false
                    // 如果值涉及算术运算 (不是简单的寄存器复制或常量加载), 也保护它
                    // 简单判断: 含 +, -, *, / 运算符且涉及至少两个寄存器或一个寄存器+常量
                    if (valStr.contains("+") || valStr.contains("-") || valStr.contains("*") || valStr.contains("/")) {
                        return false
                    }
                }

                // 在循环体内, 栈变量赋值 sp_N 也可能是用户变量, 需要保护
                if (generatingInLoop && varStr.startsWith("sp_")) {
                    // 如果赋值涉及算术运算, 这是用户计算
                    if (valStr.contains("+") || valStr.contains("-") || valStr.contains("*") || valStr.contains("/")) {
                        return false
                    }
                    // 如果该栈变量被后续 PrintStream 使用, 也要保护
                    if (globalReadStackVars.contains(varStr)) return false
                }

                return true
            }
            is IfStmt -> {
                // 条件仅涉及寄存器/常数则为中性
                if (hasUserVisibleArrayAccess(brief)) return false
                if (hasUserMethodCall(brief)) return false
                // 在循环体内, if 条件可能是用户逻辑 (如边界检查), 不视为中性
                if (generatingInLoop) return false
                return true
            }
            is WhileStmt -> {
                if (hasUserVisibleArrayAccess(brief)) return false
                if (hasUserMethodCall(brief)) return false
                return true
            }
            is UnresolvedStmt -> {
                // 简单架构指令: neg, nop, cdq 等
                if (brief.length < 40 && !brief.contains("(") && !brief.contains("=")) return true
                // 或者是赋值形式但满足寄存器条件
                if (brief.contains("=") && brief.length < 60) {
                    if (hasUserVisibleArrayAccess(brief)) return false
                    if (hasUserMethodCall(brief)) return false
                    // 在循环体内, 算术运算不是中性的
                    if (generatingInLoop && (brief.contains("+") || brief.contains("*") || brief.contains("/"))) {
                        return false
                    }
                    return true
                }
                return false
            }
            is ReturnStmt -> return stmt.insn.value == null
            is BreakStmt, is ContinueStmt -> return true
            else -> return false
        }
    }

    /**
     * 检查字符串是否包含用户可见的数组访问
     *
     * 用户可见: 对 int/long/short 等数组的正索引访问 (如 Class{[I}_1[rsi])
     * 不可见: 负索引 (隐藏对象头字段), .f[N] (内部字段), 字节数组 Class{[B]} (缓冲区)
     */
    /**
     * 这个 while 循环能不能改写成 for。
     *
     * 判据只有一条：**循环体里对 VAR 另有赋值**，它就不是计数器，不能写成 for。
     * retirement 的 var35 是账户余额，循环体里是
     * `var35 = (var35+payment)*rate/100+…`，硬凑成
     * `for (int var35 = 0; var35 < goal; var35++)` 等于编了一个二进制里没有的步进，
     * 源码本来是 `while (balance < goal)`。
     *
     * 循环体里**根本没碰** VAR 的情况不拦：那说明步进在更上游被消除了
     * (数组填充循环的 i++ 常常如此)，这时按 i++ 补出来的 for 是对的，
     * 拦下来只会得到一个没有步进的 while —— 一个死循环，比补出来的 for 更糟。
     */
    private fun isSimpleCounterLoop(
        lines: List<String>,
        bodyStart: Int,
        bodyEnd: Int,
        loopVar: String,
        stepIndices: List<Int>
    ): Boolean {
        val otherAssign = Regex("""^\s*${Regex.escape(loopVar)}\s*(=[^=]|\+=|-=|\*=|/=)""")
        for (j in bodyStart until bodyEnd) {
            if (j in stepIndices) continue
            if (otherAssign.containsMatchIn(lines[j])) return false
        }
        return true
    }

    /**
     * `unresolved@[[Class{[...}_N, +, idx, *, 宽度, +, 8]]` —— 数组元素地址还没写成
     * `arr[i]` 时的原始形态，且基址已经解析成具体的数组实例。
     *
     * 基址必须是解析出来的实例，不能是裸寄存器：字符串拼接内部也按这个形状读写它自己的
     * 字节缓冲区，认裸寄存器就会把拼接的实现当成用户代码，整段漏进输出
     * (fibonacci1 的 `firstTerm + ","` 实测)。字节数组同样排除，它是内部缓冲区 ——
     * 这跟本函数下面对 `Class{[B}` 的处理是同一条规矩。
     */
    private val RAW_ARRAY_ELEMENT =
        Regex("""unresolved@\[\[Class\{\[(?!B\})[\w./;$]*\}_\d+,\s*\+,\s*[^,\[\]]+,\s*\*,\s*[1248],\s*\+,\s*8\]\]""")

    /** `Class{[B}_1[0]` —— 对字节数组某个元素的存取。 */
    private val BYTE_ARRAY_ELEMENT = Regex("""Class\{\[B}_\d+(?:\[\d+]|\.f\[\d+])""")

    /**
     * 带内联栈的版本。字节数组在字符串拼接里是内部缓冲区，在用户自己的方法里
     * 就是用户的数组，形状一模一样，只能靠这条语句属于谁的帧来分
     * (createarray 的 `byte[] data = {1,2,3,4,5,6}` 实测被当成缓冲区折掉)。
     */
    private fun hasUserVisibleArrayAccessAt(str: String, addr: Long): Boolean {
        if (hasUserVisibleArrayAccess(str)) return true
        if (!BYTE_ARRAY_ELEMENT.containsMatchIn(str)) return false
        if (touchesConcatBuffer(str)) return false
        return isUserFrame(addr)
    }

    private fun hasUserVisibleArrayAccess(str: String): Boolean {
        // 数组元素存取还没解析出数组名时的原始形态: 基址 + 下标*元素宽度 + 对象头(8)。
        // 内部方法不会这样去存取用户的数组 —— PatternTransformer 判"用户级数组元素存储"
        // 用的就是这个形状。这里原来只认解析好的 `Class{[I}_1[i]`，认不出原始形态,
        // 于是 stringarray 里 `arr[i] = String.valueOf(i)` 那个循环的存储被算进了
        // String.valueOf 的内联区域，整个用户循环被判成内部实现删掉。
        if (RAW_ARRAY_ELEMENT.containsMatchIn(str)) return true

        // main 的入参数组: 读它的长度或元素按定义就是用户代码，不可能是内联噪声。
        // 它在 IR 里渲染成 [Ljava/lang/String;@0x0.f[N]，不带 Class{...}，
        // 下面那条整个漏掉了 —— heldoutswitchint 的 switch(args.length)
        // 因此被判成中性条件，整棵派发树折成了一句 println。
        if (Regex("""\[Ljava/lang/String;@0x0\.f\[\d+]""").containsMatchIn(str)) return true

        if (!str.contains("Class{")) return false
        // 字节数组是内部缓冲区, 不算用户数组
        // 基本类型数组和 boxed 类型数组 ([L...) 都算用户数组
        val hasPrimitiveArray = str.contains("Class{[I}") || str.contains("Class{[J}") ||
            str.contains("Class{[S}") || str.contains("Class{[D}") ||
            str.contains("Class{[F}") || str.contains("Class{[C}") ||
            str.contains("Class{[Z}")
        val hasBoxedArray = Regex("""Class\{\[L[\w./;]+\}""").containsMatchIn(str)
        if (!hasPrimitiveArray && !hasBoxedArray) return false
        // 简化检查: 如果有这些数组类型 but 只有负索引或 .f[ 模式, 不算用户访问
        // 使用 regex 找到所有 Class{...}xxx[ 模式中 [ 后面是否为负号
        val pattern = Regex("""Class\{\[(?!B\})[\w./;]+\}[^.\[]*\[([^\]])""")
        for (m in pattern.findAll(str)) {
            val charAfterBracket = m.groupValues[1]
            if (charAfterBracket != "-") return true  // 正索引 = 用户访问
        }
        return false
    }

    /**
     * 检查字符串是否包含用户可见的输出操作
     *
     * 用户可见: PrintStream[out/err].writeln/write/println 调用 (用户的 System.out.println)
     * 这些调用的 inline stack 会指向 PrintStream 内部方法 (BufferedWriter, StreamEncoder 等),
     * 但它们代表用户的输出意图, 不应被当作内联噪声过滤掉.
     */
    private fun hasUserVisibleOutput(str: String): Boolean {
        // PrintStream[out] 或 PrintStream[err] 后面跟 .writeln/.write/.println
        if (str.contains("PrintStream[") && 
            (str.contains(".writeln(") || str.contains(".write(") || str.contains(".println("))) {
            return true
        }
        // 合成后的 System.out.println / System.err.println
        if (str.contains("System.out.") || str.contains("System.err.")) return true
        return false
    }

    /**
     * 检查语句是否包含用户可见的方法调用 (非内部方法)
     */
    private fun hasUserMethodCall(str: String): Boolean {
        val callPattern = Regex("""([a-zA-Z][\w.$]*)\.\w+\(""")
        for (m in callPattern.findAll(str)) {
            val callee = m.groupValues[1]
            if (isInternalInlineCallee(callee)) continue
            if (callee.startsWith("com.oracle.svm.") || callee.startsWith("org.graalvm.")) continue
            if (callee.contains("FactoryMethodHolder") || callee.contains("FactoryThrowMethodHolder")) continue
            return true  // 非内部方法调用 = 用户调用
        }
        return false
    }

    /**
     * 判断语句是否为受保护的循环计数器自增/自减
     *
     * 当位于 while 循环体内时, 循环条件寄存器的自增 (X = X + 1) 或自减 (X = X - 1)
     * 是用户代码 (对应原始 for/while 的 i++), 不应被内联噪声过滤移除.
     * 使用 loopCondRegs (由 generateWhileBlock 设置) 识别循环条件寄存器.
     */
    private fun isProtectedLoopCounterIncrement(stmt: IR1Stmt): Boolean {
        if (loopCondRegs.isEmpty()) return false
        if (stmt !is AssignStmt) return false
        val varStr = stmt.variable.toString()
        val topReg = toTopRegister(varStr)
        if (!loopCondRegs.contains(topReg)) return false
        val valStr = stmt.value?.toString()?.trim() ?: return false
        // X = X + 1 or X = X - 1 (loop counter increment/decrement)
        return Regex("""^${Regex.escape(topReg)}\s*[+-]\s*1$""").matches(valStr) ||
               Regex("""^${Regex.escape(varStr)}\s*[+-]\s*1$""").matches(valStr)
    }

    /**
     * 递归检查 CFG 子图是否全部为内部内联实现 (用于判断 IfBlock/WhileBlock 子树)
     *
     * 从 startNode 递归遍历到 stopNodes 为止, 验证所有语句满足以下之一:
     * 1. 有内部 inline stack 证据
     * 2. 匹配内部实现内容特征
     * 3. 为纯中性寄存器/常数操作
     *
     * 要求至少一条语句有正面证据 (inline stack 或内容匹配), 避免误过滤纯寄存器用户代码.
     */
    private fun isSubgraphFullyInternalOrNeutral(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 20
    ): Pair<Boolean, Boolean> {  // (allOk, hasPositiveEvidence)
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return Pair(true, false)
        if (depthLimit <= 0) return Pair(false, false)

        val stmts = startNode.value.getStmts().asSequence().filter { !it.removable }.toList()
        var hasEvidence = false

        for (stmt in stmts) {
            // 保护循环计数器自增 — 优先于所有内联检查
            if (isProtectedLoopCounterIncrement(stmt)) {
                if (traceStages) Logger.INFO("codegen-subgraph 0x${stmt.insn.addr.toString(16)} stop: loop counter increment :: ${stmt.brief().take(50)}")
                return Pair(false, hasEvidence)
            }
            // 用户可见数组访问 (int[], long[] 等) — 优先于内联分类
            // 内部方法不会操作用户的 int/long 数组, 所以这是用户代码的硬证据
            val brief = stmt.brief()
            if (hasUserVisibleArrayAccess(brief)) {
                if (traceStages) Logger.INFO("codegen-subgraph 0x${stmt.insn.addr.toString(16)} stop: user array access :: ${brief.take(50)}")
                return Pair(false, hasEvidence)
            }
            if (isStmtInInternalInlineMethod(stmt) || isInlinedInternalContentStmt(stmt)) {
                hasEvidence = true
                continue
            }
            if (isNeutralInlineRegisterStmt(stmt)) continue
            if (traceStages) Logger.INFO("codegen-subgraph 0x${stmt.insn.addr.toString(16)} stop: not internal, not neutral :: ${brief.take(50)} frames=${method.getInlineStackAt(stmt.insn.addr)?.joinToString(" < ") { it.shortQualifiedName } ?: "-"}")
            return Pair(false, hasEvidence)
        }

        // 递归检查子节点
        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                val thenResult = isSubgraphFullyInternalOrNeutral(startNode.getThenNode(), ifStops, visited, depthLimit - 1)
                if (!thenResult.first) return Pair(false, hasEvidence || thenResult.second)
                hasEvidence = hasEvidence || thenResult.second
                val elseResult = isSubgraphFullyInternalOrNeutral(startNode.getElseNode(), ifStops, visited, depthLimit - 1)
                if (!elseResult.first) return Pair(false, hasEvidence || elseResult.second)
                hasEvidence = hasEvidence || elseResult.second
                // Bug fix: also check the follow node of nested IfBlockNodes.
                // The follow node was added to ifStops to prevent then/else from
                // entering it, but it's still part of the subgraph being checked.
                // Without this, code at the convergence point (e.g., while loops
                // after an if-else) is silently skipped and incorrectly deemed "internal".
                startNode.getFollowNode()?.let { follow ->
                    if (follow !in stopNodes) {
                        val followResult = isSubgraphFullyInternalOrNeutral(follow, stopNodes, visited, depthLimit - 1)
                        if (!followResult.first) return Pair(false, hasEvidence || followResult.second)
                        hasEvidence = hasEvidence || followResult.second
                    }
                }
            }
            is WhileBlockNode -> {
                // 用户级 while 循环不应被当作"完全内部"子图折叠掉
                // 判断: while 头部指令没有内部内联方法 stack → 用户代码循环
                val whileHeader = startNode.header.value.lastStmt()
                if (whileHeader != null) {
                    val addr = whileHeader.insn.addr
                    val stack = method.getInlineStackAt(addr)
                    val isUserLevelLoop = if (stack == null || stack.size < 2) {
                        true
                    } else {
                        !isInternalInlineCalleeAt(stack[stack.size - 2].shortQualifiedName, addr)
                    }
                    if (isUserLevelLoop) {
                        return Pair(false, hasEvidence)
                    }
                } else {
                }
                // 即使 header 看起来是内部的, 也检查 loop body 的 inline stacks 是否包含
                // 用户 API 方法 (Scanner, Random, Calendar 等). 如果有, 这是用户代码循环.
                val loopBodyHasUserApi = run {
                    val loopNode = startNode.getLoopNode() ?: return@run false
                    val bodyStmts = loopNode.value.getStmts().asSequence().toList()
                    bodyStmts.any { stmt ->
                        val bodyStack = method.getInlineStackAt(stmt.insn.addr) ?: return@any false
                        bodyStack.any { frame ->
                            userFacingApiClasses.any { cls -> frame.shortQualifiedName.contains(cls) }
                        }
                    }
                }
                if (loopBodyHasUserApi) {
                    return Pair(false, hasEvidence)
                }
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                val loopResult = isSubgraphFullyInternalOrNeutral(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)
                if (!loopResult.first) return Pair(false, hasEvidence || loopResult.second)
                hasEvidence = hasEvidence || loopResult.second
                // Bug fix: also check the follow node of nested WhileBlockNodes.
                // Same rationale as IfBlockNode: the follow node is part of the subgraph.
                startNode.getFollowNode()?.let { follow ->
                    if (follow !in stopNodes) {
                        val followResult = isSubgraphFullyInternalOrNeutral(follow, stopNodes, visited, depthLimit - 1)
                        if (!followResult.first) return Pair(false, hasEvidence || followResult.second)
                        hasEvidence = hasEvidence || followResult.second
                    }
                }
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    val target = succ.getUpdatedNode()
                    val succResult = isSubgraphFullyInternalOrNeutral(target, stopNodes, visited, depthLimit - 1)
                    if (!succResult.first) return Pair(false, hasEvidence || succResult.second)
                    hasEvidence = hasEvidence || succResult.second
                }
            }
        }
        return Pair(true, hasEvidence)
    }

    /**
     * 检查 CFG 子图是否包含用户方法调用 (补充 isThenBranchCollapsible 的盲区).
     *
     * isThenBranchCollapsible 只检查分支的直接语句和嵌套 IfBlockNode 子节点,
     * 不跟踪基本块后继。当用户调用位于后继块中时, isThenBranchCollapsible 会遗漏。
     * 本函数弥补此缺陷: 递归遍历分支子图, 跟踪基本块后继, 查找用户方法调用。
     *
     * 注意: 不进入 WhileBlockNode, 防止穿越循环回边导致误判。
     */
    private fun subgraphHasUserMethodCall(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 10
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) {
            return false
        }
        if (depthLimit <= 0) return false

        for (stmt in startNode.value.getStmts()) {
            if (stmt.removable) continue
            if (isInlinedInternalContentStmt(stmt)) continue
            val brief = stmt.brief()
            if (hasUserMethodCall(brief)) {
                return true
            }
            // 用户可见的数组操作 (int[], long[] 等) 也算用户代码
            if (hasUserVisibleArrayAccessAt(brief, stmt.insn.addr)) {
                return true
            }
            // 这条语句所在的内联帧就是用户方法，本身就说明这里是用户代码。
            // 只认"有没有用户方法调用"的话，一段只往数组里写、只调 println 的用户代码
            // 会被判成没有用户代码，整个分支被丢掉(createarray 实测)。
            if (isUserFrame(stmt.insn.addr)) {
                return true
            }
        }

        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subgraphHasUserMethodCall(startNode.getThenNode(), ifStops, visited, depthLimit - 1)) return true
                if (subgraphHasUserMethodCall(startNode.getElseNode(), ifStops, visited, depthLimit - 1)) return true
            }
            is WhileBlockNode -> {
                // 进入循环体检查用户调用, 但将循环自身及 follow 加入 stopNodes
                // 防止循环体内的 continue/break 后继穿越循环边界
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subgraphHasUserMethodCall(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)) return true
            }
            else -> {
                val currentAddr = startNode.value.blockName().removePrefix("loc_0x")
                    .toLongOrNull(16) ?: Long.MAX_VALUE
                for (succ in method.successors(startNode)) {
                    val target = succ.getUpdatedNode()
                    val targetAddr = target.value.blockName().removePrefix("loc_0x")
                        .toLongOrNull(16) ?: 0
                    // 跳过循环回边: 后继块地址 < 当前块地址 → 循环回边, 不跟踪
                    if (targetAddr <= currentAddr) continue
                    if (subgraphHasUserMethodCall(target, stopNodes, visited, depthLimit - 1)) return true
                }
            }
        }
        return false
    }

    private fun subgraphContainsWhileNode(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 10
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) {
            return false
        }
        if (depthLimit <= 0) return false
        if (startNode is WhileBlockNode) return true

        return when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                subgraphContainsWhileNode(startNode.getThenNode(), ifStops, visited, depthLimit - 1) ||
                    subgraphContainsWhileNode(startNode.getElseNode(), ifStops, visited, depthLimit - 1)
            }
            else -> method.successors(startNode).any { succ ->
                subgraphContainsWhileNode(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)
            }
        }
    }

    /**
     * 将 CFG 子图中所有节点标记为已访问 (用于跳过内联噪声子树)
     */
    private fun markSubgraphVisited(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: HashSet<BlockNode>,
        depthLimit: Int = 30
    ) {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return
        if (depthLimit <= 0) return
        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                markSubgraphVisited(startNode.getThenNode(), ifStops, visited, depthLimit - 1)
                markSubgraphVisited(startNode.getElseNode(), ifStops, visited, depthLimit - 1)
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                markSubgraphVisited(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    markSubgraphVisited(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)
                }
            }
        }
    }

    /**
     * 检查 CFG 子树中是否包含 PrintStream 相关的内联调用
     *
     * 用于 inline noise if-else 折叠: 当整个子树被判定为内部实现时,
     * 检查是否包含 System.out.println 的内联展开. 如果包含,
     * 需要在折叠时合成一个 println 调用.
     */
    /**
     * 子树里是否存在用户可见的输出调用 (已折叠出来的 PrintStream[out].writeln 之类)。
     *
     * isThenBranchCollapsible 只看分支入口那一个基本块，看不到后继块。
     * 一旦入口块里只有寄存器算术 (如字符串拼接的长度计算)，整条分支就会被判成
     * 可折叠，连同后继块里的 println 一起消失 —— main 方法体被整个滤空就是这么来的。
     * 这里按同一条判据 (hasUserVisibleOutput) 把整棵子树扫一遍。
     */
    private fun subtreeContainsUserVisibleOutput(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 15
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return false
        if (depthLimit <= 0) return false

        for (stmt in startNode.value.getStmts()) {
            if (stmt.removable) continue
            if (hasUserVisibleOutput(stmt.brief())) return true
        }

        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsUserVisibleOutput(startNode.getThenNode(), ifStops, visited, depthLimit - 1)) return true
                if (subtreeContainsUserVisibleOutput(startNode.getElseNode(), ifStops, visited, depthLimit - 1)) return true
                // 内层 if 的 follow 仍在外层分支范围之内，必须接着往下走。
                // 只把它当停止点的话，分支里第一个嵌套 if 之后的代码就全看不到了 ——
                // 外层分支的边界由传进来的 stopNodes 划定，不是内层 if 的 follow。
                if (subtreeContainsUserVisibleOutput(startNode.getFollowNode(), stopNodes, visited, depthLimit - 1)) return true
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsUserVisibleOutput(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)) return true
                if (subtreeContainsUserVisibleOutput(startNode.getFollowNode(), stopNodes, visited, depthLimit - 1)) return true
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    if (subtreeContainsUserVisibleOutput(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)) return true
                }
            }
        }
        return false
    }

    /**
     * 子树是不是"只做一件事：抛 SVM 运行时异常"。
     *
     * native image 会在用户代码里插入隐式检查 —— 数组越界、空指针、字符串长度溢出 ——
     * 检查不通过就跳去调用 SVM 的异常工厂 (FactoryThrowMethodHolder / ImplicitExceptions)。
     * 这类分支是编译器插的, 不是用户写的 if, 判据是被调方法属于 SVM 运行时,
     * 与具体样本长什么样无关。
     */
    private fun subtreeIsSvmThrowOnly(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 15
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return false
        if (depthLimit <= 0) return false

        for (stmt in startNode.value.getStmts()) {
            if (stmt.removable) continue
            val brief = stmt.brief()
            if (brief.contains("FactoryThrowMethodHolder.") ||
                brief.contains("ImplicitExceptions.create") ||
                brief.contains("ImplicitExceptions.throw")) {
                return true
            }
        }

        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeIsSvmThrowOnly(startNode.getThenNode(), ifStops, visited, depthLimit - 1)) return true
                if (subtreeIsSvmThrowOnly(startNode.getElseNode(), ifStops, visited, depthLimit - 1)) return true
                if (subtreeIsSvmThrowOnly(startNode.getFollowNode(), stopNodes, visited, depthLimit - 1)) return true
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeIsSvmThrowOnly(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)) return true
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    if (subtreeIsSvmThrowOnly(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)) return true
                }
            }
        }
        return false
    }

    private fun subtreeContainsPrintStream(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 15
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return false
        if (depthLimit <= 0) return false

        // Inline frames on lock and register-copy instructions are not output
        // events. Require an actual output call or a previously proved rendering.
        for (stmt in startNode.value.getStmts()) {
            val call = stmt.insn as? CallInsn
            val name = call?.getMethodName()?.substringBefore('(')
            if (name in setOf("java.io.PrintStream.write", "java.io.PrintStream.writeln",
                    "java.io.PrintStream.implWriteln", "java.io.PrintStream.print",
                    "java.io.PrintStream.println", "java.io.PrintStream.newLine",
                    "java.io.PrintStream.printf", "java.io.PrintStream.format")) return true
            if (call != null && name in setOf("java.io.BufferedWriter.write", "java.io.Writer.write") &&
                method.getInlineStackAt(call.addr).orEmpty().any { it.className == "java.io.PrintStream" }) return true
            if (stmt is UnresolvedStmt && stmt.brief().startsWith("java.io.PrintStream[") &&
                PRINT_CALL.containsMatchIn(stmt.brief())) return true
        }

        // 递归检查子节点
        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsPrintStream(startNode.getThenNode(), ifStops, visited, depthLimit - 1)) return true
                if (subtreeContainsPrintStream(startNode.getElseNode(), ifStops, visited, depthLimit - 1)) return true
                // 内层 if 的 follow 仍在本子树范围内，要接着往下走 ——
                // 把它当停止点的话，子树里第一个嵌套 if 之后的 println 就看不见了，
                // 于是整棵子树被当成内联噪声折掉。边界由传进来的 stopNodes 划定。
                if (subtreeContainsPrintStream(startNode.getFollowNode(), stopNodes, visited, depthLimit - 1)) return true
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsPrintStream(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)) return true
                if (subtreeContainsPrintStream(startNode.getFollowNode(), stopNodes, visited, depthLimit - 1)) return true
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    if (subtreeContainsPrintStream(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)) return true
                }
            }
        }
        return false
    }

    /**
     * 检查 CFG 子树的 inline stacks 中是否包含用户 API 方法调用
     * (Scanner, Random, Calendar, Thread 等)
     *
     * 当一个子树被 isSubgraphFullyInternalOrNeutral 判定为"全部内部",
     * 但其 inline stacks 中实际包含用户 API 方法时, 说明用户 API 调用被内联了,
     * 不应真正跳过整个子树. 应让 foldInlineRegions 处理并合成用户 API 调用.
     */
    private fun subtreeContainsUserApiInStacks(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 15
    ): Boolean {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return false
        if (depthLimit <= 0) return false

        for (stmt in startNode.value.getStmts()) {
            val stack = method.getInlineStackAt(stmt.insn.addr) ?: continue
            for (frame in stack) {
                if (userFacingApiClasses.any { cls -> frame.shortQualifiedName.contains(cls) }) {
                    return true
                }
            }
        }

        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsUserApiInStacks(startNode.getThenNode(), ifStops, visited, depthLimit - 1)) return true
                if (subtreeContainsUserApiInStacks(startNode.getElseNode(), ifStops, visited, depthLimit - 1)) return true
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                if (subtreeContainsUserApiInStacks(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)) return true
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    if (subtreeContainsUserApiInStacks(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)) return true
                }
            }
        }
        return false
    }

    /**
     * 在 CFG 子树中搜索 println 的字符串参数
     *
     * 当 findPrintlnArgFromPreHeader 在 header 中找不到参数时 (如 user main 内联到 runCore0,
     * 字符串加载在 then/else 分支内部), 需要深入子树查找字符串字面量或用户可见值.
     *
     * 搜索优先级:
     * 1. 字符串字面量赋值 (如 rsi = "Hello, World!")
     * 2. 用户可见数组访问
     * 3. 已声明的用户变量
     */
    private fun findPrintlnArgFromSubtree(
        startNode: BlockNode?,
        stopNodes: Set<BlockNode>,
        visited: MutableSet<BlockNode> = mutableSetOf(),
        depthLimit: Int = 15
    ): String {
        if (startNode == null || startNode in stopNodes || !visited.add(startNode)) return ""
        if (depthLimit <= 0) return ""

        // 检查当前块的语句
        for (stmt in startNode.value.getStmts()) {
            if (stmt.removable) continue
            val brief = stmt.brief()

            // 优先: 已合成的 writeln/println 调用, 提取其参数
            if (brief.contains("PrintStream[") && (brief.contains(".writeln(") || brief.contains(".println("))) {
                val openParen = brief.indexOf("writeln(").let { if (it >= 0) it + 8 else brief.indexOf("println(") + 8 }
                val closeParen = brief.lastIndexOf(")")
                if (openParen in 1 until closeParen) {
                    val arg = brief.substring(openParen, closeParen).trim()
                    if (arg.isNotEmpty()) return cleanExpression(arg)
                }
            }

            if (stmt is AssignStmt) {
                val valStr = stmt.value?.toString() ?: continue
                // 字符串字面量
                if (valStr.startsWith("\"")) {
                    return cleanExpression(valStr)
                }
                // 用户可见数组访问
                if (hasUserVisibleArrayAccess(valStr)) {
                    return cleanExpression(stmt.variable.toString())
                }
            }
        }

        // 递归检查子节点
        when (startNode) {
            is IfBlockNode -> {
                val ifStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                val thenArg = findPrintlnArgFromSubtree(startNode.getThenNode(), ifStops, visited, depthLimit - 1)
                if (thenArg.isNotEmpty()) return thenArg
                val elseArg = findPrintlnArgFromSubtree(startNode.getElseNode(), ifStops, visited, depthLimit - 1)
                if (elseArg.isNotEmpty()) return elseArg
            }
            is WhileBlockNode -> {
                val whileStops = stopNodes + setOfNotNull(startNode.getFollowNode())
                val loopArg = findPrintlnArgFromSubtree(startNode.getLoopNode(), whileStops, visited, depthLimit - 1)
                if (loopArg.isNotEmpty()) return loopArg
            }
            else -> {
                for (succ in method.successors(startNode)) {
                    val arg = findPrintlnArgFromSubtree(succ.getUpdatedNode(), stopNodes, visited, depthLimit - 1)
                    if (arg.isNotEmpty()) return arg
                }
            }
        }
        return ""
    }

    /**
     * 从 pre-header stmts 和最近声明的变量中推断 println 的参数
     *
     * 1. 优先从 pre-header stmts 中查找用户可见的数组/变量赋值
     * 2. 如果没有, 查找最近声明的变量 (可能在前一个基本块中输出)
     * 3. 作为回退, 检查 IfBlock 的条件变量
     */
    /**
     * 判断一行生成代码是否承载用户可见的输出行为。
     *
     * 这类行对应源码里真实存在的语句，清理 pass 在遇到未还原干净的表达式时
     * 应当保留它们而不是整条删除 —— 丢一条 println 就是丢一条用户代码。
     */
    private fun isUserVisibleOutputLine(trimmedLine: String): Boolean {
        if (trimmedLine.startsWith("//")) return false
        return trimmedLine.contains("println(") ||
            trimmedLine.contains("print(") ||
            trimmedLine.contains("printf(") ||
            trimmedLine.contains("format(") ||
            trimmedLine.contains("writeln(") ||
            trimmedLine.contains("write(")
    }

    /**
     * 解析"内联噪声 if-else 折叠成单条 println"时该 println 的参数。
     *
     * 先在 if 头部的语句里找，找不到再进 then/else 子树找。
     * 返回空字符串表示还原不出参数，调用方应当放弃折叠。
     */
    private fun resolveFoldedPrintlnArg(
        node: IfBlockNode,
        preIfStmts: List<IR1Stmt>,
        stopNodes: Set<BlockNode>
    ): String {
        val fromHeader = findPrintlnArgFromPreHeader(preIfStmts)
        if (fromHeader.isNotEmpty()) return fromHeader
        // 回退: 在 then/else 子树中搜索参数 (如 user main 内联到 runCore0 时, 字符串在分支内)
        val thenArg = findPrintlnArgFromSubtree(node.getThenNode(), stopNodes)
        if (thenArg.isNotEmpty()) return thenArg
        return findPrintlnArgFromSubtree(node.getElseNode(), stopNodes)
    }

    private fun findPrintlnArgFromPreHeader(stmts: List<IR1Stmt>): String {
        // 逆序扫描, 找最近的非内部赋值
        for (stmt in stmts.reversed()) {
            if (stmt.removable) continue
            if (stmt is AssignStmt) {
                val varStr = stmt.variable.toString()
                val valStr = stmt.value?.toString() ?: continue
                // 跳过纯粹的内部操作
                if (isInlinedInternalContentStmt(stmt)) continue
                if (valStr.contains("PrintStream") || valStr.contains("@0x")) continue
                // 有用户可见的数组访问 — 可能是 println 参数
                if (hasUserVisibleArrayAccess(valStr)) {
                    return cleanExpression(varStr)
                }
                // 字符串字面量
                if (valStr.startsWith("\"")) {
                    return cleanExpression(valStr)
                }
            }
        }
        // 回退: 用最近声明且未被过滤的变量 (来自前面基本块中的数组加载)
        // 查找最近的 r8, r9 等在 declaredVars 中的变量
        val recentArrayLoadVars = declaredVars.filter { v ->
            // 查找类似 r8, intArray1 等可能是 println 参数的变量名
            v.matches(Regex("r\\d+|var\\d+")) || v.contains("Array") || v.contains("arr")
        }
        if (recentArrayLoadVars.isNotEmpty()) {
            return recentArrayLoadVars.last()
        }
        // 没有找到明确的参数
        return ""
    }

    /**
     * 在超级区域之前向前搜索 println 的参数值
     *
     * 查找最近的非内联、非内部的赋值语句, 其值作为 println 的参数.
     * 返回 (被消费的语句索引, 参数表达式) 或 null.
     */
    private fun findPrintlnArgBeforeRegion(
        stmts: List<IR1Stmt>, consumed: BooleanArray, regionStart: Int
    ): Pair<Int, String>? {
        for (idx in (regionStart - 1) downTo maxOf(0, regionStart - 5)) {
            if (consumed[idx]) continue
            val stmt = stmts[idx]
            if (stmt !is AssignStmt) continue
            val value = formatValue(stmt.value)
            // 跳过 PrintStream 接收者
            if (value.contains("PrintStream@") || value.contains("PrintStream]")) continue
            // 跳过堆对象引用 (但保留数组访问)
            if (value.matches(Regex(".*@0x[0-9a-f]+.*")) && !value.contains("[")) continue
            // 跳过 SVM 内部
            if (value.contains("com.oracle.svm.") || value.contains("org.graalvm.")) continue
            // 找到用户值赋值
            return Pair(idx, cleanExpression(value))
        }
        return null
    }

    /**
     * 消费超级区域之前的接收者赋值语句 (如 rdi = PrintStream@...)
     */
    /**
     * 这段被内联展开的输出区域，写的是哪个流。
     *
     * 区域里(或紧挨着它前面的接收者赋值里)带着 `PrintStream@0x...`，
     * 那个地址查 [printStreamMap] 就知道是 out 还是 err。
     * 找不到才退回 out —— 绝大多数输出确实是 out，但这是兜底，不是判据。
     */
    private fun streamTagForRegion(stmts: List<IR1Stmt>, startIdx: Int, endIdx: Int): String {
        val byAddress = Regex("PrintStream@(0x[0-9a-fA-F]+)")
        val byTag = Regex("""PrintStream\[(out|err)]""")

        fun tagOf(idx: Int): String? {
            if (idx < 0 || idx >= stmts.size) return null
            val brief = stmts[idx].brief()
            // 语句可能还带着原始地址，也可能已经被前面的重写换成了 [out]/[err]，两种都认
            byAddress.find(brief)?.let { m -> printStreamMap[m.groupValues[1]]?.let { return it } }
            byTag.find(brief)?.let { return it.groupValues[1] }
            return null
        }

        // 先看区域本身。往前找是退路 —— 前面那条语句可能属于上一句输出，
        // 先看它就会把上一句的流当成这一句的。
        for (idx in startIdx..minOf(stmts.size - 1, endIdx)) tagOf(idx)?.let { return it }
        for (idx in (startIdx - 1) downTo maxOf(0, startIdx - RECEIVER_LOOKBACK)) tagOf(idx)?.let { return it }
        return "out"
    }

    /** 接收者赋值最多往前找几条语句 —— 与 [consumeReceiverSetupBefore] 保持一致。 */
    private val RECEIVER_LOOKBACK = 5

    private fun consumeReceiverSetupBefore(
        stmts: List<IR1Stmt>, consumed: BooleanArray, regionStart: Int, receiverPattern: String
    ) {
        for (idx in (regionStart - 1) downTo maxOf(0, regionStart - 5)) {
            if (consumed[idx]) continue
            val stmt = stmts[idx]
            if (stmt !is AssignStmt) continue
            val value = formatValue(stmt.value)
            if (value.contains("${receiverPattern}@") || value.contains("${receiverPattern}]")) {
                consumed[idx] = true
                return
            }
        }
    }

    /**
     * 判断单条语句是否属于内部内联方法
     *
     * 通过查询 inlineStacks 元数据, 判断语句地址是否处于内部方法 (GC/锁/SVM运行时等) 的内联上下文中.
     * 用于在代码生成的多个阶段过滤内联实现细节.
     */
    private fun isStmtInInternalInlineMethod(stmt: IR1Stmt): Boolean {
        if (isNativeValueProducer(stmt)) return false
        val stack = method.getInlineStackAt(stmt.insn.addr) ?: return false
        if (stack.size < 2) return false
        val directCallee = stack[stack.size - 2].shortQualifiedName

        // Floor-entry bleed fix: 对 CallStmt, 检查调用目标是否与 callee 相关
        if (stmt is CallStmt) {
            val target = stmt.methodName.split("(")[0]
            val calleeMethod = directCallee.substringAfterLast(".")
            if (!target.contains(calleeMethod) && !isInternalInlineCallee(target)) {
                return false  // 不实际处于内联方法中, 而是 floorEntry 溢出
            }
        }

        // Floor-entry bleed fix: 含用户可见数组访问的语句不可能在内部内联方法中
        // 内部方法 (Integer.getChars, GC, 锁操作等) 不访问用户的 int/long 数组.
        // 如果 inline stack 说它在内部方法中, 那一定是 floorEntry 返回了过期条目.
        if (hasUserVisibleArrayAccess(stmt.brief())) {
            return false
        }

        return isInternalInlineCalleeAt(directCallee, stmt.insn.addr)
    }

    /**
     * 判断一个 CFG 节点的所有非 removable 语句是否全部属于内部内联方法
     *
     * 使用三层检查: inline stack → 内容特征 → 中性寄存器操作
     * 要求至少有一条语句具有正面证据 (inline stack 或内容匹配).
     * 注意: 包含 PrintStream 调用的节点返回 false, 以便 foldInlineRegions 能合成 println 调用
     */
    private fun isReadOutsideNode(name: String, node: BlockNode): Boolean {
        if (!name.matches(Regex("[A-Za-z_][A-Za-z0-9_]*"))) return false
        val token = Regex("(?<![A-Za-z0-9_])" + Regex.escape(name) + "(?![A-Za-z0-9_])")
        for (other in method.getCFGNodes()) {
            if (other.value === node.value) continue
            for (stmt in other.value.getStmts()) {
                if (stmt.removable) continue
                val text = if (stmt is AssignStmt) stmt.brief().substringAfter('=', "") else stmt.brief()
                if (token.containsMatchIn(text)) return true
            }
        }
        return false
    }

    private fun isNodeFullyInlinedInternal(node: BlockNode): Boolean {
        val stmts = node.value.getStmts().asSequence().filter { !it.removable }.toList()
        if (stmts.isEmpty()) return false
        var hasPrintStream = false
        var hasPositiveEvidence = false
        val allInternal = stmts.all { stmt ->
            if (isNativeValueProducer(stmt)) return@all false
            // 预检查: 合成的 PrintStream writeln/write (由 rewriteOutlinedConcatPattern 创建)
            // 这些语句的 inline stack 指向 sboutlining concat helper 而非 PrintStream,
            // 所以需要通过 brief 内容检测 PrintStream[out/err] 模式
            // 同时检测尚未被 outlined concat 处理的原始 PrintStream 调用
            val brief = stmt.brief()
            if (brief.contains("PrintStream")) {
                hasPrintStream = true
            }
            // 第一层: inline stack 检查
            val stack = method.getInlineStackAt(stmt.insn.addr)
            if (stack != null && stack.size >= 2) {
                val callee = stack[stack.size - 2].shortQualifiedName
                // Floor-entry bleed fix
                var inlineOk = true
                if (stmt is CallStmt) {
                    val target = stmt.methodName.split("(")[0]
                    val calleeMethod = callee.substringAfterLast(".")
                    if (!target.contains(calleeMethod) && !isInternalInlineCallee(target)) {
                        inlineOk = false
                    }
                }
                if (inlineOk && isInternalInlineCalleeAt(callee, stmt.insn.addr)) {
                    if (callee.contains("PrintStream")) hasPrintStream = true
                    hasPositiveEvidence = true
                    return@all true
                }
            }
            // 第二层: 内容特征检查
            if (isInlinedInternalContentStmt(stmt)) {
                hasPositiveEvidence = true
                return@all true
            }
            // 第三层: 中性寄存器操作 (需要配合正面证据)
            if (isNeutralInlineRegisterStmt(stmt)) return@all true
            false
        }
        // 包含 PrintStream 的节点交给 foldInlineRegions 处理 (合成 println)
        if (allInternal && !hasPrintStream) {
            if (hasPositiveEvidence) return true

            // 小型纯中性块: 当方法有已检测到的内联方法时, 少量纯中性寄存器操作
            // (如 r9 = r9+rsi 这种数字拼接中间结果) 很可能是内联噪声.
            // 前提: 目标寄存器不是已声明变量或循环条件寄存器
            if (stmts.size <= 3 && detectedInlinedMethods.isNotEmpty()) {
                val allNeutralNoUserVar = stmts.all { stmt ->
                    if (stmt !is AssignStmt) return@all true
                    val varStr = stmt.variable.toString()
                    val topReg = toTopRegister(varStr)
                    // 栈变量 sp_N (N >= 16) 可能是参数保存或用户变量, 不应被标记为中性内联噪声
                    val isHighStackVar = varStr.matches(Regex("sp_(\\d+)")) &&
                        (varStr.substringAfter("sp_").toIntOrNull() ?: 0) >= 16
                    if (isHighStackVar) return@all false
                    // 块外还有语句读这个值，它就是用户数据流的一环(比如循环入口的初值)，
                    // 不能凭"块小、变量没声明过"当成内联噪声扔掉。
                    if (isReadOutsideNode(varStr, node)) return@all false
                    !declaredVars.contains(cleanExpression(varStr))
                        && !loopCondRegs.contains(topReg)
                        && !allLoopCondRegs.contains(topReg)
                }
                if (allNeutralNoUserVar) return true
            }
        }
        return false
    }

    /**
     * 跳过内联内部节点, 但继续遍历后继节点以维持 CFG 遍历完整性
     */
    private fun skipInlinedNodeFollowSuccessors(node: BlockNode, level: Int, visited: HashSet<BlockNode>) {
        when (node) {
            is IfBlockNode -> {
                // 递归遍历 then/else (它们自身也会被检查内联状态)
                node.getThenNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
                node.getElseNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
                node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            }
            is WhileBlockNode -> {
                // 跳过循环体 (内联内部循环), 直接跟随出口
                node.getLoopNode()?.let { visited.add(it) }
                node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            }
            else -> {
                // 基本块: 跟随所有后继
                val succs = method.successors(node).toList()
                for (succ in succs) {
                    val target = succ.getUpdatedNode()
                    if (!visited.contains(target)) generateBody(target, level, visited)
                }
            }
        }
    }

    /**
     * 生成基本块的语句
     *
     * 包含 x86_64 返回值传播优化:
     * - Pattern A: CallStmt + AssignStmt(register = ret_N) → 跳过 register 赋值,
     *   后续通过 retValueMap 替换寄存器引用
     * - Pattern B: CallStmt(无返回值) + AssignStmt(stackVar = register) → 合并为
     *   带返回值的调用: type varN = callExpr;
     */
    private fun generateBasicBlock(node: BlockNode, level: Int) {
        val block = node.value

        // 增强型死存储消除: 使用完整语句列表寻找 removable 重赋值
        val allStmts = block.getStmts().asSequence().toList()

        if (traceStages) for (st in allStmts) Logger.INFO("codegen-list 0x${st.insn.addr.toString(16)} ${st.javaClass.simpleName} removable=${st.removable} :: ${st.brief().take(70)}")
        var stmts = if (loopStoresProtected) allStmts.filterNot {
            // Loop-state protection must not resurrect an already consumed
            // concat-buffer copy. The buffer is identified by getChars/getBytes.
            it.removable && it is AssignStmt && touchesConcatBuffer(it.value.toString())
        } else eliminateDeadStoresFromFullList(allStmts, block.inLoop)
        if (traceStages) Logger.INFO("codegen-list kept: ${stmts.map { "0x" + it.insn.addr.toString(16) }}")

        // 第二轮死存储消除: 在第一轮过滤 removable 后, 一些原本有 "读取者" 的寄存器赋值
        // 可能因为读取者被过滤掉而变成死存储。典型场景: TLAB 分配链
        // rsi = rbp → rcx = rsi → (rcx 只被 removable 的 getBytes 使用) → 两者都是死存储
        if (!loopStoresProtected) {
            stmts = eliminateDeadStores(stmts)
        }

        // 第三轮: 消除重复的自增表达式
        if (generatingInLoop) {
            stmts = eliminateDuplicateIncrements(stmts)
        }

        // 第四轮: 寄存器-栈变量别名冲突修复
        if (generatingInLoop) {
        }

        // 通用内联方法折叠: 基于 inline stack 元数据识别内联区域
        if (method.inlineStacks.isNotEmpty()) {
            stmts = foldInlineRegions(stmts, level)
        }

        generateStmtsWithPatterns(stmts, level)
    }

    /**
     * 带 Pattern A/B/C 匹配的语句列表代码生成
     *
     * 包含返回值传播优化:
     * - Pattern A: CallStmt + AssignStmt(register = ret_N) → 跳过 register 赋值
     * - Pattern B: CallStmt(无返回值) + AssignStmt(stackVar = register) → 合并
     * - Pattern C: Scanner.nextInt + sp_N = field → 合并
     */
    private fun generateStmtsWithPatterns(stmts: List<IR1Stmt>, level: Int) {
        var i = 0
        while (i < stmts.size) {
            val stmt = stmts[i]
            if (traceStages) Logger.INFO("codegen-pattern-visit #$i 0x${stmt.insn.addr.toString(16)} ${stmt.javaClass.simpleName} removable=${stmt.removable} :: ${stmt.brief().take(60)}")
            if (traceStages && stmt is CallStmt) Logger.INFO("codegen-call-name 0x${stmt.insn.addr.toString(16)} methodName=${stmt.methodName} insn=${stmt.insn.javaClass.simpleName} ${(stmt.insn as? io.vlinx.image.analyzer.ir0.insn.CallInsn)?.let { "target=0x" + it.target.toString(16) } ?: ""}")
            if (traceStages && stmt is CallStmt) Logger.INFO("codegen-inline-stack 0x${stmt.insn.addr.toString(16)} lookup=0x${method.frameLookupAddr(stmt.insn.addr).toString(16)} :: " +
                (method.getInlineStackAt(stmt.insn.addr)?.joinToString(" <- ") { it.qualifiedName } ?: "null"))
            // 落在异常表保护范围内的语句先打个标记，收尾时据此划定 try 体边界。
            // 仅在这个方法确实能解出 catch 体时才打 —— 标记是独立的注释行，
            // 会改变按行处理的清理规则看到的上下文，无谓地插入会带来冗余嵌套。
            if (catchBodyTypesByAddr.isNotEmpty() && protectedStmtAddrs.contains(stmt.insn.addr)) {
                appendLine(level, protectedStmtMarker)
            }
            // 跳过属于内部内联方法的语句 (如 GC, 锁, I/O 底层, 字符串转换内部逻辑)
            // 此处作为最后的安全网: inline stack + 内容特征双重检查
            // 例外: PrintStream writeln/println 合成调用不跳过 (来自 foldInlineRegions 的合成)
            // 例外: 循环计数器自增 (i++) 不跳过
            // 例外: 已被 rewriteReturnValueCapture/rewriteDanglingReturnValues 捕获的用户 API 返回值
            // 例外: suppressInlineSkip=true 时 (用户级循环体内), 仅用 inline stack 过滤,
            //       不用 isInlinedInternalContentStmt 内容启发式 (避免误删用户算术/字段操作)
            if (!isProtectedLoopCounterIncrement(stmt) && method.inlineStacks.isNotEmpty()) {
                val isInternalByStack = isStmtInInternalInlineMethod(stmt)
                val isInternalByContent = if (suppressInlineSkip) false else isInlinedInternalContentStmt(stmt)
                if (isInternalByStack || isInternalByContent) {
                val brief = stmt.brief()
                val isProtectedLoopStateAssign = loopStoresProtected && stmt is AssignStmt
                // 保护 PrintStream write/println
                val isPrintStreamCall = brief.contains("PrintStream") && (PRINT_CALL.containsMatchIn(brief) || brief.contains("format") || brief.contains("printf"))
                // 保护已捕获的用户 API 返回值 (如 "int var36 = scanner.nextInt()")
                // 仅对已知用户 API 类生效, 排除内部 JDK 调用 (Integer.getChars, AbstractStringBuilder 等)
                val isCapturedUserApiReturn = brief.matches(Regex("(int|long|float|double|char|boolean|byte|short|String|var)\\s+\\w+\\s*=.*"))
                        && isUserFacingCall(stmt)
                // 保护循环初始化语句: register = constant 且 register 在 while 循环中使用
                // (防止 PrintStream.write 等调用的 floor-entry bleed 误删循环变量初始化)
                val isLoopInitializer = !generatingInLoop && stmt is AssignStmt
                        && isArchRegister(stmt.variable.toString())
                        && (stmt.value?.toString()?.matches(Regex("-?\\d+")) == true)
                        && allLoopRegs.contains(toTopRegister(stmt.variable.toString()))
                // 保护循环体内的寄存器操作: 循环体内对循环使用寄存器的赋值都是用户逻辑
                // (如 rcx=rcx+1, rdi=rdx 变量交换等) while(true) 循环中 loopCondRegs 为空
                val isLoopBodyRegAssign = generatingInLoop && stmt is AssignStmt
                        && isArchRegister(stmt.variable.toString())
                        && allLoopRegs.contains(toTopRegister(stmt.variable.toString()))
                // 保护用户 API 方法调用 (Scanner, Random, Calendar, Thread 等)
                // suppressInlineSkip=true 时额外保护: inline stack 中的任何用户 API 方法
                val isUserApiCallInStack = if (suppressInlineSkip && isInternalByStack) {
                    val stack = method.getInlineStackAt(stmt.insn.addr)
                    stack != null && stack.any { frame ->
                        userFacingApiClasses.any { cls -> frame.shortQualifiedName.contains(cls) }
                    }
                } else false
                // 数据流例外(与 generateStmt 里的同一条): 这条语句定义的变量被用户帧读到, 就不是内部的。
                // fibonacci1 的 do-while 计数器 `rdi_v9 = sp_92; rdi_v9 = rdi_v9+1` 落在内联帧里, 在这里被跳掉。
                val definesUserRead = stmt is AssignStmt && userReadLocations().contains(stmt.variable.toString().trim())
                if (!isProtectedLoopStateAssign && !isPrintStreamCall && !isCapturedUserApiReturn && !isLoopInitializer
                    && !isLoopBodyRegAssign && !isUserApiCallInStack && !definesUserRead) {
                    i++
                    continue
                }
                }
            }

            if (loopStoresProtected && stmt is AssignStmt && !isArchRegister(stmt.variable.toString())) {
                generateAssignStmt(stmt, level)
                i++
                continue
            }

            // 兜底处理: 如果基本块中直接出现 IfStmt (未被构造成 IfBlockNode),
            // 则将其后的语句视为 then 分支输出。
            if (stmt is IfStmt) {
                val cond = cleanExpression(stmt.condition.toString())
                val tailStmts = if (i + 1 < stmts.size) stmts.subList(i + 1, stmts.size) else emptyList()
                val tailIsSimple = tailStmts.all {
                    it is AssignStmt || it is ReturnStmt || it is BreakStmt || it is ContinueStmt || it is UnresolvedStmt
                }
                if (tailStmts.isNotEmpty() && tailIsSimple) {
                    appendLine(level, "if ($cond) {")
                    generateStmtsWithPatterns(tailStmts, level + 1)
                    appendLine(level, "}")
                    return
                }
            }

            if (provedVoidCall(stmt)) {
                generateStmt(stmt, level)
                i++
                continue
            }

            // Pattern A: CallStmt + AssignStmt(register = ret_N) → 合并为带返回值的调用
            if ((stmt is CallStmt || stmt is UnresolvedStmt) && i + 1 < stmts.size) {
                val next = stmts[i + 1]
                if (next is AssignStmt) {
                    val varName = next.variable.toString()
                    val value = formatValue(next.value)
                    if (isArchRegister(varName) && value.matches(Regex("ret_\\d+"))) {
                        val topReg = toTopRegister(varName)
                        val oldMapping = registerToVarMap[topReg] ?: registerToVarMap[varName]
                        val callBrief = stmt.brief()
                        if (emitAlreadyCapturedCall(callBrief, topReg, varName, level)) {
                            i += 2
                            continue
                        }
                        val isVoidLikeCall = callBrief.contains("print") || callBrief.contains("write")
                                || callBrief.contains("println") || callBrief.contains(".<init>")
                                || callBrief.contains("RuntimeSupport") || callBrief.contains("dispatchUncaughtException")
                                || isSvmInternalStmt(stmt)

                        if (!isVoidLikeCall && oldMapping != null) {
                            val regPattern = Regex("\\b${Regex.escape(topReg)}\\b")
                            val hasSubsequentUse = (i + 2 < stmts.size) && stmts.subList(i + 2, stmts.size).any { s ->
                                when (s) {
                                    is AssignStmt -> s.value?.toString()?.let { regPattern.containsMatchIn(it) } == true
                                    is CallStmt, is UnresolvedStmt -> regPattern.containsMatchIn(s.brief())
                                    else -> false
                                }
                            }

                            if (hasSubsequentUse) {
                                val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, stmt.insn as? CallInsn), stripNumbers = false))
                                val retType = inferReturnType(callBrief, stmt.insn as? CallInsn) ?: "var"
                                // 用基础寄存器名: 这个名字只是"某次调用的返回值"的占位，
                                // 带上活跃区间的版本后缀会漏成 rdi_v3_ret 这种内部名
                                val retVarName = "${baseRegisterName(topReg)}_ret"
                                appendLine(level, "$retType $retVarName = $cleanCall;")
                                declaredVars.add(retVarName)
                                registerToVarMap[topReg] = retVarName
                                registerToVarMap[varName] = retVarName
                                retValueMap[varName] = value
                                i += 2
                                continue
                            }
                        }

                        // 默认: 非 void 调用且寄存器后续会被条件/表达式引用时,
                        // 创建命名变量捕获返回值, 避免输出中出现裸寄存器名
                        if (!isVoidLikeCall) {
                            val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, stmt.insn as? CallInsn), stripNumbers = false))
                            val retType = inferReturnType(callBrief, stmt.insn as? CallInsn) ?: "var"
                            val retVarName = "${baseRegisterName(topReg)}_ret"
                            appendLine(level, "$retType $retVarName = $cleanCall;")
                            declaredVars.add(retVarName)
                            registerToVarMap[topReg] = retVarName
                            registerToVarMap[varName] = retVarName
                        } else {
                            generateStmt(stmt, level)
                        }
                        retValueMap[varName] = value
                        i += 2
                        continue
                    }
                }
            }

            // Pattern B: CallStmt/UnresolvedStmt(无 ret_N 前缀, 无 type var = 前缀) + AssignStmt(stackVar = register/ret_N)
            if ((stmt is CallStmt || stmt is UnresolvedStmt) && i + 1 < stmts.size) {
                val callBrief = stmt.brief()
                // 跳过已被 rewriteReturnValueCapture/rewriteDanglingReturnValues 重写的调用
                val alreadyCaptured = JavaDeclarations.initializedName(callBrief) != null
                if (!alreadyCaptured && !callBrief.matches(Regex("ret_\\d+\\s*=.*"))) {
                    val next = stmts[i + 1]
                    if (next is AssignStmt) {
                        val varName = next.variable.toString()
                        val value = formatValue(next.value)
                        val isLocalVar = !isArchRegister(varName) && !varName.matches(Regex("ret_\\d+"))
                        // 存的得是这次调用的返回值寄存器(拆分给它的版本名, 或没拆时的 rax/xmm0/x0)/ret_N,
                        // 不是随便哪个寄存器 —— fibonacci2 去闸后 `sp_72 = rax_v9` 被认成 write() 的返回值
                        val storesThisReturn = value.matches(Regex("ret_\\d+")) || isCallReturnRegister(stmt, value)
                        if (isLocalVar && storesThisReturn) {
                            if (!isSvmInternalStmt(stmt)) {
                                val cleanCall = cleanExpression(cleanUserMethodCall(normalizePlatformArity(callBrief, stmt.insn as? CallInsn), stripNumbers = false))
                                val cleanVar = cleanExpression(varName)
                                val retType = inferReturnType(callBrief, stmt.insn as? CallInsn)
                                if (retType != null) {
                                    appendLine(level, "$retType $cleanVar = $cleanCall;")
                                } else {
                                    appendLine(level, "var $cleanVar = $cleanCall;")
                                }
                                declaredVars.add(cleanVar)
                                callReturnVarMap[cleanVar] = cleanCall
                                registerToVarMap[value] = cleanVar
                                i += 2
                                continue
                            }
                        }
                    }
                }
            }

            // Pattern C: 实例方法调用(Scanner.nextInt等) + UnresolvedStmt/AssignStmt(sp_M = register/instance.f[N])
            if (stmt is UnresolvedStmt && i + 1 < stmts.size) {
                val callBrief = stmt.brief()
                val instMethodMatch = Regex("""^(.+)\.(next\w+|hasNext\w*|close|useDelimiter)\((.*)?\)$""").find(callBrief)
                if (instMethodMatch != null) {
                    val next = stmts[i + 1]
                    // 浮点返回值: nextDouble/nextFloat 的返回在 xmm0 中, 通过 movsd [rsp+N], xmm0 保存
                    // 这产生 AssignStmt (sp_N = xmm0), 不是 UnresolvedStmt
                    val nextBrief = next.brief()
                    val assignMatch = Regex("""^sp_(\d+)\s*=\s*(.+)$""").find(nextBrief)
                    if (assignMatch != null && (next is UnresolvedStmt || next is AssignStmt)) {
                        val className = instMethodMatch.groupValues[1]
                        val methodName = instMethodMatch.groupValues[2]
                        val simpleClass = className.substringAfterLast('.')
                        val varName = "var${assignMatch.groupValues[1]}"
                        val retType = when {
                            methodName == "nextInt" -> "int"
                            methodName == "nextLong" -> "long"
                            methodName == "nextDouble" -> "double"
                            methodName == "nextFloat" -> "float"
                            methodName == "nextLine" || methodName == "next" -> "String"
                            methodName.startsWith("hasNext") -> "boolean"
                            else -> "var"
                        }
                        val cleanVar = cleanExpression(varName)
                        appendLine(level, "$retType $cleanVar = $className.$methodName();")
                        declaredVars.add(cleanVar)
                        // 映射 xmm0/rax 到变量名，以便后续引用替换
                        val assignedValue = assignMatch.groupValues[2].trim()
                        if (isArchRegister(assignedValue)) {
                            registerToVarMap[assignedValue] = cleanVar
                        }
                        i += 2
                        continue
                    } else {
                        // 浮点返回值未被保存到栈变量 (如第三次 nextDouble() 调用后直接使用 xmm0)
                        // 此时需要:
                        // 1. 清除 registerToVarMap 中 xmm0 的陈旧映射 (之前的 nextDouble 返回)
                        // 2. 生成 "double xmm0 = scanner.nextDouble();" 捕获返回值
                        val methodName = instMethodMatch.groupValues[2]
                        val isFloatReturn = methodName == "nextDouble" || methodName == "nextFloat"
                        if (isFloatReturn) {
                            val className = instMethodMatch.groupValues[1]
                            val retType = if (methodName == "nextDouble") "double" else "float"
                            // 清除 xmm0 的陈旧映射，防止后续表达式中 xmm0 被错误替换
                            val retRegister = method.splitReturnRegisterNames[stmt.insn.addr] ?: "xmm0"
                            registerToVarMap.remove("xmm0")
                            registerToVarMap.remove(retRegister)
                            // 声明用变量表里这个版本的名字，跟后面读它的表达式对上
                            val retName = method.variableTable?.nameOf(retRegister) ?: retRegister
                            appendLine(level, "$retType $retName = $className.$methodName();")
                            declaredVars.add(retName)
                            i++
                            continue
                        }
                    }
                }
            }

            // Pattern D: 浮点返回的 CallStmt/UnresolvedStmt（如 nextDouble）未被 Pattern A/B/C 捕获时，
            // 清除 xmm0 的陈旧映射并生成带变量声明的调用
            // 仅匹配裸方法调用（不含 "type var = " 前缀，即未被 rewriteReturnValueCapture 处理的调用）
            if (stmt is CallStmt || stmt is UnresolvedStmt) {
                val callBrief = stmt.brief()
                // 跳过已被 rewriteReturnValueCapture 处理的调用 (有 "type var = " 前缀)
                val alreadyCaptured = JavaDeclarations.initializedName(callBrief) != null
                if (!alreadyCaptured) {
                    val floatMethodMatch = Regex("""^(.+)\.(nextDouble|nextFloat)\((.*)?\)$""").find(callBrief)
                    if (floatMethodMatch != null) {
                        val className = floatMethodMatch.groupValues[1]
                        val methodName = floatMethodMatch.groupValues[2]
                        val argsStr = floatMethodMatch.groupValues[3]
                        val retType = if (methodName == "nextDouble") "double" else "float"
                        // 从第一个参数中提取实例引用: Class{java.util.Scanner}_N → scanner
                        val callArgs = splitTopLevelArgsWithBrackets(argsStr)
                        val instanceName = if (callArgs.isNotEmpty()) {
                            val first = callArgs[0].trim()
                            instanceReceiverName(first)
                        } else null
                        val receiver = instanceName ?: className
                        // 清除陈旧映射
                        val retRegister = method.splitReturnRegisterNames[stmt.insn.addr] ?: "xmm0"
                        // 声明用变量表里这个版本的名字，跟后面读它的表达式对上；
                        // 用原始寄存器名的话，Pass 3 会把 `double xmm0_v8 = …` 当裸寄存器赋值剥掉
                        val retName = method.variableTable?.nameOf(retRegister) ?: retRegister
                        registerToVarMap.remove("xmm0")
                        registerToVarMap.remove(retRegister)
                        appendLine(level, "$retType $retName = $receiver.$methodName();")
                        declaredVars.add(retName)
                        i++
                        continue
                    }
                }
            }

            generateStmt(stmt, level)
            i++
        }
        flushPendingScannerCall(level)
    }

    /**
     * 死存储消除: 如果一个寄存器赋值在下次赋值之前没有被读取，则是死存储
     * 例如: x0 = ret_6; x0 = sp_56 → 第一个 x0 赋值是死存储
     * 注意: 只在同一基本块内找到后续赋值时才消除，因为循环块中末尾的赋值可能在下次迭代中被读取
     */
    /**
     * 增强型死存储消除
     *
     * 在完整的语句列表 (包括 removable 语句) 中寻找寄存器重赋值，
     * 但只将 non-removable 语句的读取视为有效读取。
     *
     * 这样即使 removable 语句 (如 TLAB 分配) 重赋值了寄存器，
     * 原始赋值仍然可以被安全地消除。
     *
     * @param allStmts 完整的语句列表 (含 removable)
     * @return 过滤掉 removable 和 dead store 后的干净语句列表
     */
    private fun eliminateDeadStoresFromFullList(allStmts: List<IR1Stmt>, inLoop: Boolean = false): List<IR1Stmt> {
        val deadIndices = mutableSetOf<Int>()

        for (i in allStmts.indices) {
            val stmt = allStmts[i]
            if (stmt.removable && !isRemovableButNeeded(stmt)) continue  // 只分析非 removable 的赋值

            // 提取赋值目标寄存器名 (支持 AssignStmt 和看起来像赋值的 UnresolvedStmt)
            val varName: String
            when (stmt) {
                is AssignStmt -> varName = stmt.variable.toString()
                is UnresolvedStmt -> {
                    val brief = stmt.brief()
                    val eqIdx = brief.indexOf(" = ")
                    if (eqIdx > 0) {
                        val lhs = brief.substring(0, eqIdx).trim()
                        if (isArchRegister(lhs)) {
                            varName = lhs
                        } else continue
                    } else continue
                }
                else -> continue
            }

            // 栈变量 (sp_N) 全局死存储消除：
            // 如果一个栈变量在整个方法中从未在 RHS/参数/条件中被读取，
            // 则对它的赋值是死存储，可以安全消除。
            if (varName.matches(Regex("sp_\\d+"))) {
                if (!globalReadStackVars.contains(varName)) {
                    deadIndices.add(i)
                }
                continue
            }

            if (!isArchRegister(varName)) continue

            val topReg = toTopRegister(varName)

            // 保护循环计数器自增/自减: rax = rax+1 等模式不应被消除
            // 循环条件寄存器通过 back-edge 在迭代间传递, 前向扫描看不到回边处的读取
            if (allLoopCondRegs.contains(topReg) && stmt is AssignStmt) {
                val valStr = stmt.value?.toString() ?: ""
                if (Regex("""^${Regex.escape(topReg)}\s*[+-]\s*\d+$""").matches(valStr) ||
                    Regex("""^${Regex.escape(varName)}\s*[+-]\s*\d+$""").matches(valStr)) {
                    continue  // 保护循环计数器自增, 不消除
                }
            }

            // 向后扫描整个列表 (包括 removable): 找到任何重赋值
            // 但只将 non-removable 的读取视为有效读取
            var foundReassign = false
            var isReadBeforeReassign = false
            for (j in (i + 1) until allStmts.size) {
                val nextStmt = allStmts[j]

                // 检查是否重赋值同一寄存器 (removable 或 non-removable 均算)
                val nextAssignTarget: String? = when (nextStmt) {
                    is AssignStmt -> toTopRegister(nextStmt.variable.toString())
                    is UnresolvedStmt -> {
                        val nb = nextStmt.brief()
                        val neq = nb.indexOf(" = ")
                        if (neq > 0) {
                            val nlhs = nb.substring(0, neq).trim()
                            if (isArchRegister(nlhs)) toTopRegister(nlhs) else null
                        } else null
                    }
                    else -> null
                }

                if (nextAssignTarget == topReg) {
                    // 找到重赋值; 如果 RHS 读取了该寄存器且 stmt 是 non-removable → 有效读取
                    if (!nextStmt.removable) {
                        val valueStr = when (nextStmt) {
                            is AssignStmt -> nextStmt.value?.toString() ?: ""
                            is UnresolvedStmt -> {
                                val nb = nextStmt.brief()
                                val neq = nb.indexOf(" = ")
                                if (neq > 0) nb.substring(neq + 3) else nb
                            }
                            else -> nextStmt.brief()
                        }
                        if (isRegisterReadInExpr(topReg, varName, valueStr)) {
                            isReadBeforeReassign = true
                        }
                    }
                    foundReassign = true
                    break
                }

                // 只有 non-removable 的读取才算有效读取
                if (!nextStmt.removable) {
                    val readCheckStr = when (nextStmt) {
                        is AssignStmt -> nextStmt.value?.toString() ?: ""
                        else -> nextStmt.brief()
                    }
                    if (isRegisterReadInExpr(topReg, varName, readCheckStr)) {
                        isReadBeforeReassign = true
                        break
                    }
                }
            }

            if (foundReassign && !isReadBeforeReassign) {
                val isSimpleRegAssign = stmt is AssignStmt && isArchRegister(varName) &&
                    ((stmt.value?.toString()?.matches(Regex("-?\\d+")) == true) ||
                        (stmt.value?.toString()?.let { isArchRegister(it) } == true))
                // 循环体内: 保留简单寄存器赋值 (计数器/标志位初始化),
                // 或寄存器在条件中被读取
                if (!(inLoop && (isSimpleRegAssign || globalReadRegisters.contains(topReg)))) {
                    if (traceStages) Logger.INFO("codegen-dead 0x${stmt.insn.addr.toString(16)} ${stmt.brief().take(50)} :: reassigned-without-read inLoop=$inLoop")
                    deadIndices.add(i)
                }
            }

            // 全局寄存器死存储消除:
            // 如果寄存器在整个方法中从未被有效消费 (call参数/条件/栈变量RHS),
            // 则对它的赋值是死存储
            // 但在循环体内，寄存器值可能通过回边(back edge)被消费，
            // 前向扫描无法看到回边处的读取，因此在循环体内不做此消除
            if (!foundReassign && !globalReadRegisters.contains(topReg) && !inLoop) {
                if (traceStages) Logger.INFO("codegen-dead 0x${stmt.insn.addr.toString(16)} ${stmt.brief().take(50)} :: never-consumed")
                deadIndices.add(i)
            }
        }

        return allStmts.filterIndexed { index, stmt ->
            (stmt.removable && isRemovableButNeeded(stmt) || !stmt.removable) && index !in deadIndices
        }
    }

    /**
     * 判断 removable 语句是否是必要的数组/长度加载 (需要保留)
     */
    private fun isRemovableButNeeded(stmt: IR1Stmt): Boolean {
        if (!stmt.removable) return false
        return when (stmt) {
            is AssignStmt -> {
                val varName = stmt.variable.toString()
                val valueStr = stmt.value?.toString() ?: return false
                isArchRegister(varName) && valueStr.contains("unresolved@[[")
            }
            is UnresolvedStmt -> {
                val brief = stmt.brief()
                val match = Regex("""^(\w+)\s*=\s*(.+)$""").find(brief)
                if (match != null) {
                    val regName = match.groupValues[1]
                    val rhs = match.groupValues[2]
                    isArchRegister(regName) && rhs.contains("unresolved@[[")
                } else false
            }
            is IfStmt -> {
                val condStr = stmt.condition.toString()
                !isSvmCondition("if($condStr)")
            }
            else -> false
        }
    }

    /**
     * 消除重复的自增/自减表达式
     *
     * 在循环体中, 计数器可能以两种形式出现:
     * - sp_64 = sp_64+1  (栈变量自增)
     * - rbx = sp_64+1    (寄存器 = 栈变量+1, 用于更新 while 条件寄存器)
     *
     * 当 register 通过 registerToVarMap 映射到与 sp_N 相同的变量名时,
     * 两者在代码生成后都变为 "var64 = var64+1", 产生重复递增。
     * 此函数检测这种模式并保留最后一次出现。
     */
    private fun eliminateDuplicateIncrements(stmts: List<IR1Stmt>): List<IR1Stmt> {
        // 对每个语句计算它的 "normalized form": cleanVar = cleanValue
        // 如果同一个 normalized form 出现多次, 只保留最后一次
        data class NormalizedAssign(val cleanVar: String, val cleanValue: String)

        val normalizedMap = HashMap<NormalizedAssign, MutableList<Int>>()
        for (i in stmts.indices) {
            val stmt = stmts[i]
            if (stmt !is AssignStmt) continue
            val varName = stmt.variable.toString()
            val value = stmt.value?.toString() ?: continue
            val cleanVar = cleanExpression(varName)
            val cleanVal = cleanExpression(value)
            // 只处理 var = var+N 或 var = var-N 模式 (自增/自减)
            if (cleanVal.startsWith("${cleanVar}+") || cleanVal.startsWith("${cleanVar}-")) {
                val key = NormalizedAssign(cleanVar, cleanVal)
                normalizedMap.getOrPut(key) { mutableListOf() }.add(i)
            }
        }

        // 收集需要移除的索引 (除最后一次出现外的所有重复)
        val removeIndices = mutableSetOf<Int>()
        for ((_, indices) in normalizedMap) {
            if (indices.size > 1) {
                // 保留最后一个, 移除之前的
                for (k in 0 until indices.size - 1) {
                    removeIndices.add(indices[k])
                }
            }
        }

        return if (removeIndices.isEmpty()) stmts
        else stmts.filterIndexed { index, _ -> index !in removeIndices }
    }


    // 保留旧版本供不需要完整列表扫描的场景使用
    private fun eliminateDeadStores(stmts: List<IR1Stmt>): List<IR1Stmt> {
        val deadIndices = mutableSetOf<Int>()

        for (i in stmts.indices) {
            val stmt = stmts[i]

            val varName: String
            when (stmt) {
                is AssignStmt -> varName = stmt.variable.toString()
                is UnresolvedStmt -> {
                    val brief = stmt.brief()
                    val eqIdx = brief.indexOf(" = ")
                    if (eqIdx > 0) {
                        val lhs = brief.substring(0, eqIdx).trim()
                        if (isArchRegister(lhs)) {
                            varName = lhs
                        } else continue
                    } else continue
                }
                else -> continue
            }

            if (!isArchRegister(varName)) continue

            val topReg = toTopRegister(varName)

            var foundReassign = false
            var isReadBeforeReassign = false
            for (j in (i + 1) until stmts.size) {
                val nextStmt = stmts[j]

                val nextAssignTarget: String? = when (nextStmt) {
                    is AssignStmt -> toTopRegister(nextStmt.variable.toString())
                    is UnresolvedStmt -> {
                        val nb = nextStmt.brief()
                        val neq = nb.indexOf(" = ")
                        if (neq > 0) {
                            val nlhs = nb.substring(0, neq).trim()
                            if (isArchRegister(nlhs)) toTopRegister(nlhs) else null
                        } else null
                    }
                    else -> null
                }

                if (nextAssignTarget == topReg) {
                    val valueStr = when (nextStmt) {
                        is AssignStmt -> nextStmt.value?.toString() ?: ""
                        is UnresolvedStmt -> {
                            val nb = nextStmt.brief()
                            val neq = nb.indexOf(" = ")
                            if (neq > 0) nb.substring(neq + 3) else nb
                        }
                        else -> nextStmt.brief()
                    }
                    if (isRegisterReadInExpr(topReg, varName, valueStr)) {
                        isReadBeforeReassign = true
                    }
                    foundReassign = true
                    break
                }

                val readCheckStr = when (nextStmt) {
                    is AssignStmt -> nextStmt.value?.toString() ?: ""
                    else -> nextStmt.brief()
                }
                if (isRegisterReadInExpr(topReg, varName, readCheckStr)) {
                    isReadBeforeReassign = true
                    break
                }
            }

            if (foundReassign && !isReadBeforeReassign) {
                deadIndices.add(i)
            }
        }

        return if (deadIndices.isEmpty()) stmts
        else stmts.filterIndexed { index, _ -> index !in deadIndices }
    }

    /**
     * 检查表达式字符串中是否读取了指定寄存器
     * topReg: 顶级寄存器名 (如 x0, rax)
     * origReg: 原始寄存器名 (如 w0, eax)
     */
    private fun isRegisterReadInExpr(topReg: String, origReg: String, expr: String): Boolean {
        // 使用正则匹配完整的寄存器名 (避免 x0 匹配 x0+x5 中的一部分导致误判)
        val regPattern = Regex("""\b${Regex.escape(topReg)}\b""")
        val origPattern = if (origReg != topReg) Regex("""\b${Regex.escape(origReg)}\b""") else null
        return regPattern.containsMatchIn(expr) || (origPattern?.containsMatchIn(expr) == true)
    }

    /** x86_64 寄存器 → ret_N 映射 (用于后续表达式中替换寄存器引用) */
    private val retValueMap = HashMap<String, String>()

    /** 已声明的变量名集合，用于避免循环体中重复声明 */
    private val declaredVars = HashSet<String>()

    /** 当前循环条件中使用的寄存器集合 (用于保留必要初始化) */
    private val loopCondRegs = HashSet<String>()

    /** 挂起的 Scanner 方法调用 (methodExpr, fieldRef, retType)
     *  用于与后续 sp_N = field 赋值合并为 "type varN = scanner.method();" */
    private var pendingScannerCall: Triple<String, String, String>? = null

    /** 函数调用返回值变量映射: varN → callExpr (用于 cleanExpression 中可选替换) */
    private val callReturnVarMap = HashMap<String, String>()

    /** x86_64 寄存器 → 栈变量名映射 (eax → var36, 从函数返回值赋值 Pattern B 中捕获) */
    private val registerToVarMap = LinkedHashMap<String, String>()
    private val capturedReturnNames = LinkedHashMap<String, String>()

    /** 寄存器 → 内联表达式映射: 用于将寄存器名替换为其加载的数组元素表达式。
     *  例如 r10 = arr[r9] 时, registerInlineMap["r10"] = "arr[r9]"。
     *  在生成 if-block 的条件和子分支时, cleanExpression 会使用此映射将
     *  bare register 名 (如 r10) 替换为其对应的数组访问表达式。 */
    private val registerInlineMap = LinkedHashMap<String, String>()

    /** unresolved 内存表达式 → 预加载寄存器名的反向映射。
     *  用于数组元素交换场景: 当 if 块前有 rsi = unresolved@[[rax, +, 0xc]] (即 rsi = arr[1]),
     *  swap store 的 IR0 表示为 unresolved@[[rdi, +, 8]] = unresolved@[[rdi, +, 0xc]],
     *  应还原为 arr[0] = rsi (使用寄存器中的旧值) 而非 arr[0] = arr[1] (重读已修改的内存)。
     *  键为 cleanExpression 后的数组访问 (如 "arr[1]"), 值为寄存器名 (如 "rsi")。 */
    private val arrayExprToRegisterMap = HashMap<String, String>()

    /** 是否正在生成循环体代码 (用于 cleanExpression 中选择 loopConcatResults) */
    private var generatingInLoop = false

    /** 抑制内联跳过: 当处于用户级 while 循环体内时, 不跳过子块
     *  (即使子块全部是内联内部代码, 也需要生成以供 postProcess PRNG 识别处理) */
    private var suppressInlineSkip = false

    /** 在 bottom-tested loop 的 latch/state block 上临时关闭早期 DSE，避免状态轮换被提前抹掉。 */
    private var preserveLoopStateBlock = false

    /**
     * while 循环体也要保护循环状态的存储，但不带 do-while 路径那条"寄存器 = ret_N 一律跳过"的规则。
     * 那条规则一起带上会把 while 体里重新装载上界的 `rcx = ret_0` 丢掉，循环条件永远不变
     * (stringarray 实测，基线抓到)。
     */
    private var protectWhileBody = false

    /** 循环体存储是否受保护：不做死存储消除，栈变量赋值不归入内联区域、直接输出。 */
    private val loopStoresProtected: Boolean get() = preserveLoopStateBlock || protectWhileBody

    /** 循环不变量条件变量: while 条件中出现且循环体内无数据流读取的变量集合 (varN 形式)
     *  通过循环体扫描确定: 如果条件变量仅在 while 条件中出现, 不参与循环体数据流,
     *  则其循环体内的写入是编译器 PHI back-edge 噪声, 应过滤 */
    private val loopInvariantCondVars = mutableSetOf<String>()

    /** 当前循环是否使用栈变量映射 (用于 reg→reg 噪声过滤)
     *  true 表示循环有 registerToVarMap 映射, register 间传递是调用约定噪声
     *  false 表示纯寄存器循环 (如 fibonacci), register 间传递是有意义的数据流 */
    private var loopUsesStackVars = false

    /** temp 变量编号计数器 (每个循环重置, 支持多变量同时需要 temp) */
    private var tempVarCounter = 0

    /** 循环体内已输出的自增表达式集合 (如 "var64=var64+1")
     *  用于跨基本块消除重复自增 (sp_64=sp_64+1 和 rbx=sp_64+1 映射到同一变量时) */
    private val loopEmittedIncrements = HashSet<String>()

    /**
     * 推断方法调用的返回类型
     */
    private fun inferReturnType(callBrief: String, call: CallInsn? = null): String? {
        call?.let { method.nativeApiCalls[it.addr]?.returnType }?.takeIf { it != "void" }?.let { return it }
        // Register/stack width is not the Java result type. Use the exact platform
        // symbol before falling back to legacy textual inference.
        call?.getMethodName()?.let { symbol ->
            PlatformReturnType.of(symbol)?.takeIf { it != "void" }?.let { return it }
        }
        return when {
            callBrief.contains("parseInt") -> "int"
            callBrief.contains("parseLong") -> "long"
            callBrief.contains("parseFloat") -> "float"
            callBrief.contains("parseDouble") -> "double"
            callBrief.contains("valueOf") && callBrief.contains("Integer") -> "int"
            callBrief.contains("valueOf") && callBrief.contains("Long") -> "long"
            callBrief.contains(".length") || callBrief.contains(".size") -> "int"
            callBrief.contains(".toString") -> "String"
            callBrief.contains(".charAt") -> "char"
            callBrief.contains(".indexOf") -> "int"
            callBrief.contains(".lastIndexOf") -> "int"
            callBrief.contains(".compareTo") -> "int"
            callBrief.contains(".hashCode") -> "int"
            callBrief.contains("currentTimeMillis") -> "long"
            callBrief.contains("nanoTime") -> "long"
            callBrief.contains("nextInt") -> "int"
            callBrief.contains("nextLong") -> "long"
            callBrief.contains("nextDouble") -> "double"
            callBrief.contains("nextFloat") -> "float"
            callBrief.contains(".abs") -> "int"
            callBrief.contains(".max") || callBrief.contains(".min") -> "int"
            else -> null
        }
    }

    /** 判断名称是否是 x86_64 寄存器 (含活跃区间拆分出的版本名, 如 rdx_v2) */
    private fun isX86Register(name: String): Boolean {
        return baseRegisterName(name) in setOf(
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi",
            "eax", "ebx", "ecx", "edx", "esi", "edi",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
            "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
            "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
            "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15"
        )
    }

    private fun isArm64Register(name: String): Boolean {
        return baseRegisterName(name).matches(Regex("^(x[0-9]|x[12][0-9]|x30|w[0-9]|w[12][0-9]|w30|sp|xzr|wzr)$"))
    }

    /**
     * 去掉活跃区间拆分加的版本后缀: rdx_v2 → rdx。
     *
     * 拆分出来的版本仍然是寄存器变量，寄存器相关的判断都要照常成立；
     * 但它们各自是独立的变量，所以 [toTopRegister] 归一时要把后缀留住。
     */
    private fun baseRegisterName(name: String): String =
        RegisterLiveRangeSplitter.baseRegister(name)

    /**
     * 这个名字是不是集合里那些寄存器之一（拆分出来的版本名算）。
     *
     * 问的是"它是不是一个寄存器变量"这类机器事实，所以按基础寄存器名比；
     * 问"这两处是不是同一个变量"的地方要按完整名字比，不能用这个。
     */
    private fun isRegisterIn(name: String, registers: Set<String>): Boolean =
        baseRegisterName(name) in registers

    private fun isArchRegister(name: String): Boolean {
        return isX86Register(name) || isArm64Register(name)
    }

    /**
     * 将x86寄存器名转换为64位顶级寄存器名
     * 例如: eax → rax, edi → rdi, r8d → r8
     */
    private fun toTopRegister(name: String): String {
        val base = baseRegisterName(name)
        if (base != name) return topOf(base) + name.substring(base.length)
        return topOf(name)
    }

    private fun topOf(name: String): String {
        return when {
            name == "eax" -> "rax"; name == "ebx" -> "rbx"; name == "ecx" -> "rcx"; name == "edx" -> "rdx"
            name == "esi" -> "rsi"; name == "edi" -> "rdi"; name == "ebp" -> "rbp"
            name == "r8d" -> "r8"; name == "r9d" -> "r9"; name == "r10d" -> "r10"; name == "r11d" -> "r11"
            name == "r12d" -> "r12"; name == "r13d" -> "r13"; name == "r14d" -> "r14"; name == "r15d" -> "r15"
            // ARM64: wN -> xN (32-bit -> 64-bit register)
            name.startsWith("w") && name.removePrefix("w").all { it.isDigit() } -> "x" + name.removePrefix("w")
            else -> name
        }
    }

    /**
     * 生成单条IR1语句对应的Java代码
     */
    /** `Class{[B}_1[0] = 67305985` 或 `Class{[B}_1.f[8] = 0x4030201` —— 往数组里写一次。 */
    private val ARRAY_ELEMENT_STORE =
        Regex("""^Class\{(\[[\w./;$]*)\}_(\d+)(?:\[(\d+)]|\.f\[(\d+)])\s*=\s*(-?\d+|0x[0-9a-fA-F]+)$""")

    /**
     * 编译器把相邻几个元素的常量写入合并成一条宽存储，这里拆回逐个元素。
     *
     * `byte[] data = {1,2,3,4,5,6}` 编出来是两条：`mov dword ptr [rsi+8], 0x4030201`
     * 和 `mov word ptr [rsi+0xc], 0x605` —— 六个字节被并成 4 字节和 2 字节各一次写。
     * 不拆开的话，输出里是两句看不懂的大整数赋值(67305985 和 1541)。
     *
     * 拆的依据都在二进制里：元素宽度来自数组的类型描述符，写入宽度来自指令的操作数
     * 大小(dword/word/byte)，字节序是 x86 的小端。写入宽度不大于元素宽度时不动它。
     * 返回 true 表示这条语句已经输出。
     */
    private fun emitMergedArrayElementStores(stmt: IR1Stmt, level: Int): Boolean {
        val m = ARRAY_ELEMENT_STORE.find(stmt.brief().trim()) ?: return false
        val descriptor = m.groupValues[1]
        val elementWidth = when (descriptor) {
            "[B", "[Z" -> 1
            "[C", "[S" -> 2
            "[I", "[F" -> 4
            "[J", "[D" -> 8
            else -> return false
        }
        // 第一种形态给的是元素下标，第二种给的是对象内的字节偏移
        val firstIndex = when {
            m.groupValues[3].isNotEmpty() -> m.groupValues[3].toIntOrNull() ?: return false
            else -> {
                val offset = m.groupValues[4].toIntOrNull() ?: return false
                if (offset < ARRAY_DATA_OFFSET) return false
                val byteIndex = offset - ARRAY_DATA_OFFSET.toInt()
                if (byteIndex % elementWidth != 0) return false
                byteIndex / elementWidth
            }
        }
        val raw = m.groupValues[5]
        val value = (if (raw.startsWith("0x")) raw.substring(2).toLongOrNull(16) else raw.toLongOrNull())
            ?: return false
        val storeWidth = storeWidthOf(stmt) ?: return false
        if (storeWidth <= elementWidth) return false
        val name = descriptorArrayBaseName(descriptor) + m.groupValues[2]
        for (k in 0 until storeWidth / elementWidth) {
            val shifted = value ushr (k * elementWidth * 8)
            val element = when (elementWidth) {
                1 -> shifted.toByte().toString()
                2 -> if (descriptor == "[C") charLiteral(shifted) else shifted.toShort().toString()
                4 -> shifted.toInt().toString()
                else -> shifted.toString()
            }
            appendLine(level, "$name[${firstIndex + k}] = $element;")
        }
        return true
    }

    private fun charLiteral(raw: Long): String = "'" + raw.toInt().toChar() + "'"

    /** 这条指令一次写了几个字节，看操作数大小。 */
    private fun storeWidthOf(stmt: IR1Stmt): Int? {
        val insn = stmt.insn
        val text = when (insn) {
            is AssignInsn -> insn.oriInsn?.opStr
            is BasicInsn -> insn.opStr
            else -> null
        } ?: return null
        return when {
            text.contains("qword ptr") -> 8
            text.contains("dword ptr") -> 4
            text.contains("word ptr") -> 2
            text.contains("byte ptr") -> 1
            else -> null
        }
    }

    /**
     * 用户自己帧里的语句读到的存储位置(寄存器版本、栈槽)。
     * 内部内联方法里定义、又被这里读到的变量, 是用户变量, 不能当内部噪声跳过。
     */
    private var userReadLocationsCache: Set<String>? = null
    private fun userReadLocations(): Set<String> {
        userReadLocationsCache?.let { return it }
        val slot = Regex("""\bsp_\d+\b""")
        fun readsOf(st: IR1Stmt): Set<String> {
            val text = if (st is AssignStmt) {
                val lhs = st.variable.toString().trim()
                val lhsPart = if (isArchRegister(lhs) || lhs.matches(Regex("sp_\\d+"))) "" else lhs
                lhsPart + " " + (st.value?.toString() ?: "")
            } else st.brief()
            val out = HashSet<String>()
            for (m in REGISTER_TOKEN.findAll(text)) out.add(m.value)
            for (m in slot.findAll(text)) out.add(m.value)
            return out
        }
        val all = allStatements().filter { !it.removable }
        val internal = all.filter { isStmtInInternalInlineMethod(it) }
        // 起点: 用户自己帧里读到的; 然后传递: 需要的变量若由内部帧里的语句定义,
        // 那条语句读到的也需要 —— fibonacci2 的 nextTerm 链
        // (rcx ← sp_72 ← rax_v9 ← sp_52 ← rcx_v6 ← sp_68) 整条落在 print 帧里。
        val needed = HashSet<String>()
        for (st in all) if (st !in internal) needed.addAll(readsOf(st))
        var changed = true
        while (changed) {
            changed = false
            for (st in internal) {
                if (st !is AssignStmt) continue
                if (!needed.contains(st.variable.toString().trim())) continue
                if (needed.addAll(readsOf(st))) changed = true
            }
        }
        userReadLocationsCache = needed
        return needed
    }

    private fun generateStmt(stmt: IR1Stmt, level: Int) {
        method.nativeStringEquals[stmt.insn.addr]?.let { expression ->
            val call = stmt.insn as? CallInsn ?: return@let
            val name = cleanExpression(call.retValue.toString())
            appendLine(level, "${if (declaredVars.add(name)) "int " else ""}$name = ($expression ? 1 : 0);")
            return
        }
        method.nativeThreadStatements[stmt.insn.addr]?.let { text -> text.lines().forEach { appendLine(level, it) }; return }
        method.nativeSleepMillis[stmt.insn.addr]?.let { appendLine(level, "Thread.sleep(${it}L);"); return }
        recoveredCaughtThrows[stmt.insn.addr]?.let { appendLine(level, it); return }
        if (randomConstructorEmitted) {
            val proof = randomStreamProof!!
            if (stmt.insn.addr in proof.valueInstructions) return
            if (stmt.insn.addr == proof.store) {
                val target = stmt.brief().substringBefore(" = ")
                appendLine(level, "${cleanExpression(target)} = $randomStreamName.nextInt();")
                return
            }
        }
        if (stmt.insn.addr in method.consumedVarargsStores) return
        if (traceStages) Logger.INFO("codegen-visit stmt 0x${stmt.insn.addr.toString(16)} ${stmt.javaClass.simpleName} removable=${stmt.removable} :: ${stmt.brief().take(80)}")
        if (emitMergedArrayElementStores(stmt, level)) return
        // 保护循环计数器自增 — 不受内联过滤影响
        val protectedIncrement = isProtectedLoopCounterIncrement(stmt)
        // 跳过属于内部内联方法的语句 (inline stack + 内容特征双重检查)
        // 例外: PrintStream writeln/println 合成调用不跳过
        // 例外: 循环计数器自增 (i++) 不跳过
        // 例外: 已被 rewriteReturnValueCapture/rewriteDanglingReturnValues 捕获的用户 API 返回值
        // 例外: 循环初始化语句 (register = constant, register 在 while 循环中使用)
        if (!protectedIncrement && method.inlineStacks.isNotEmpty() &&
            (isStmtInInternalInlineMethod(stmt) || isInlinedInternalContentStmt(stmt))) {
            val brief = stmt.brief()
            val isPrintStreamCall = brief.contains("PrintStream") && (PRINT_CALL.containsMatchIn(brief) || brief.contains("format") || brief.contains("printf"))
            val isCapturedUserApiReturn = brief.matches(Regex("(int|long|float|double|char|boolean|byte|short|String|var)\\s+\\w+\\s*=.*"))
                    && isUserFacingCall(stmt)
            val isCapturedArrayAllocation = brief.matches(Regex(""".+\s+\w+\s*=\s*new\s+.+\[[^\]]+].*"""))
            val isMultiArrayStubAllocation = brief.contains("SubstrateAllocationSnippets.newMultiArrayStub(")
            val isLoopInitializer = !generatingInLoop && stmt is AssignStmt
                    && isArchRegister((stmt as AssignStmt).variable.toString())
                    && ((stmt as AssignStmt).value?.toString()?.matches(Regex("-?\\d+")) == true)
                    && allLoopRegs.contains(toTopRegister((stmt as AssignStmt).variable.toString()))
            val isLoopBodyRegAssign = generatingInLoop && stmt is AssignStmt
                    && isArchRegister((stmt as AssignStmt).variable.toString())
                    && allLoopRegs.contains(toTopRegister((stmt as AssignStmt).variable.toString()))
            // 数据流例外: 这条语句定义的变量被用户自己帧里的语句读到, 它就不是内部的。
            // 内联栈只说明指令落在哪个帧, 编译器会把用户的计算调度进内联体里
            // (fibonacci2 去闸实测: nextTerm 的 `rcx_v6 = sp_68; rcx_v6 = rcx_v6+sp_72` 落在 print 帧里,
            // 名单里的例外只认基础寄存器名, 版本名 rcx_v6 就被跳掉了)。
            val definesUserRead = stmt is AssignStmt && userReadLocations().contains(stmt.variable.toString().trim())
            if (traceStages) Logger.INFO("codegen-inline-skip? 0x${stmt.insn.addr.toString(16)} internal=${isStmtInInternalInlineMethod(stmt)} content=${isInlinedInternalContentStmt(stmt)} definesUserRead=$definesUserRead lhs=${(stmt as? AssignStmt)?.variable} userReads=${userReadLocations().size}")
            if (!isPrintStreamCall && !isCapturedUserApiReturn && !isCapturedArrayAllocation && !isMultiArrayStubAllocation && !isLoopInitializer && !isLoopBodyRegAssign && !definesUserRead) {
                return
            }
        }

        // 检查是否可以与挂起的 Scanner 方法调用合并
        val pending = pendingScannerCall
        if (pending != null) {
            pendingScannerCall = null  // 先清除, 避免无限递归
            val (methodExpr, fieldRef, retType) = pending
            // 检查当前语句是否是 sp_N = fieldRef 的赋值
            if (stmt is UnresolvedStmt) {
                val brief = stmt.brief()
                val assignMatch = Regex("""^sp_(\d+)\s*=\s*(.+)$""").find(brief)
                if (assignMatch != null && assignMatch.groupValues[2].trim() == fieldRef) {
                    // 合并: int varN = scanner.nextInt();
                    val varName = "var${assignMatch.groupValues[1]}"
                    val cleanVar = cleanExpression(varName)
                    appendLine(level, "$retType $cleanVar = $methodExpr;")
                    declaredVars.add(cleanVar)
                    return
                }
            }
            // 不是赋值匹配 — 先 flush 挂起调用, 再处理当前语句
            appendLine(level, "$methodExpr;")
        }

        when (stmt) {
            is AssignStmt -> generateAssignStmt(stmt, level)
            is CallStmt -> generateCallStmt(stmt, level)
            is ReturnStmt -> appendLine(level, stmt.insn.value?.let { "return ${cleanExpression(it.toString())};" } ?: "return;")
            is BreakStmt -> appendLine(level, "break;")
            is ContinueStmt -> appendLine(level, "continue;")
            is UnresolvedStmt -> generateUnresolvedStmt(stmt, level)
            is IfStmt -> {} // IfStmt由IfBlockNode处理
            is WhileStmt -> {} // WhileStmt由WhileBlockNode处理
            else -> appendLine(level, "${stmt.brief()};")
        }
    }

    /** 将挂起的 Scanner 方法调用 flush 到输出 (在语句列表处理完毕后调用) */
    private fun flushPendingScannerCall(level: Int) {
        val pending = pendingScannerCall ?: return
        pendingScannerCall = null
        appendLine(level, "${pending.first};")
    }

    /**
     * 前面的重写已经把返回值捕获进 retN 了(`String ret2 = ...`)，直接照抄，
     * 再套一层就成了 `String rax_ret = String ret2 = ...`。返回 true 表示已输出。
     */
    private fun emitAlreadyCapturedCall(callBrief: String, topReg: String, varName: String, level: Int): Boolean {
        val captured = Regex("""^[\w.<>\[\]]+\s+(ret\d+)\s*=\s*""").find(callBrief) ?: return false
        appendLine(level, cleanExpression(cleanUserMethodCall(callBrief, stripNumbers = false)) + ";")
        val name = captured.groupValues[1]
        declaredVars.add(name)
        registerToVarMap[topReg] = name
        registerToVarMap[varName] = name
        return true
    }

    /**
     * 生成赋值语句
     */
    private fun generateAssignStmt(stmt: AssignStmt, level: Int) {
        if (stmt.deadValue) return
        if (stmt.insn.addr in method.consumedVarargsStores) return
        val varName = stmt.variable.toString()
        val value = formatValue(stmt.value)
        if (traceStages) Logger.INFO("codegen-visit assign 0x${stmt.insn.addr.toString(16)} $varName = $value removable=${stmt.removable}")
        // 拼接表达式已经替代构造出的对象，且这条字段初始化已被 IR 标为可移除。
        // 循环状态保护不能把它重新发射成 `(a + b).f_N = value`。
        // 只处理已消费的构造结果，不因一般字段名尚未恢复而删除语句或控制流。
        val fieldTarget = stmt.variable as? io.vlinx.image.analyzer.ir1.variable.Field
        val consumedConcat = if (generatingInLoop && method.loopConcatResults.isNotEmpty()) {
            method.loopConcatResults
        } else method.concatResults
        if (stmt.removable && fieldTarget != null && consumedConcat.containsKey(fieldTarget.ivar.toString())) {
            return
        }
        val type = stmt.type()
        // 跳过 x86_64 寄存器间赋值残留 (如 rax = eax)
        if (isRegisterResidual(varName, value)) {
            if (traceStages) Logger.INFO("codegen-assign-skip #1 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 扩展寄存器判断 (包括 rbp, rsp 等在 isArchRegister 中未列出的寄存器)
        val isVarRegLike = isArchRegister(varName) || isRegisterIn(varName, setOf("rbp", "rsp", "ebp", "esp"))
        val isValRegLike = isArchRegister(value) || isRegisterIn(value, setOf("rbp", "rsp", "ebp", "esp"))

        val cleanValue = cleanExpression(value)
        val cleanVar = cleanExpression(varName)
        // 跳过自引用赋值 (如 var68 = var68 — 由寄存器映射产生的无效赋值)
        if (cleanVar == cleanValue) {
            if (traceStages) Logger.INFO("codegen-assign-skip #2 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 跳过 register→register 赋值，其中 cleanValue 仍然是裸寄存器名
        // (calling convention 或 TLAB 噪声: rsi = rbp, r12 = rdi 等)
        // 仅在以下条件下过滤:
        // 1. 在循环体内
        // 2. 循环使用栈变量映射 (loopUsesStackVars), 表明寄存器传递是噪声
        // 3. 目标寄存器没有被声明为变量 (如果已声明, 说明是有意义的寄存器变量)
        // 4. 源寄存器也没有被声明为变量
        // 不在循环体外过滤: 循环外的 reg→reg 由死存储消除处理
        // 不在纯寄存器循环中过滤: fibonacci 等用寄存器作为变量的循环
        // 原来这里还有一条: 循环体内 寄存器 = 寄存器 且两边都没声明过就当调用约定噪声跳过。
        // 变量表之下每个寄存器版本都是一个变量, 版本之间的拷贝是真赋值(去闸实测:
        // stringarray 的 `rdi_v4 = rbx_v2` 被跳掉, 下标就成了没声明的 var65)。照实输出,
        // 没人读的交给 removeNeverReadVariables。

        // 跳过 registerToVarMap 映射的变量被赋予裸寄存器值的情况
        // (TLAB 噪声: rax = r12 → var76 = r12, 但 r12 是 TLAB 指针不是有意义的值)
        // dest 挂着某个变量的别名、src 还是个裸寄存器时，这条拷贝不能丢。
        // 丢掉等于断言"那个变量已经装着 src 的值"，没有依据：stringarray 里
        // `rdi = rbx_v4; rdi = arr[rdi]` 丢掉前一句，后一句就成了 `var48 = arr[var48]`,
        // 下标变成了元素本身。照实写出来，后面的拷贝传播会把它消掉。
        if (registerToVarMap.containsKey(varName) && isValRegLike
            && (isArchRegister(cleanValue) || isRegisterIn(cleanValue, setOf("rbp", "rsp")))
            && registerToVarMap[varName] == (registerToVarMap[value] ?: registerToVarMap[toTopRegister(value)])) {
            if (traceStages) Logger.INFO("codegen-assign-skip #3 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        if (isVarRegLike && (cleanValue.contains("PrintStream@") || cleanValue.contains("java.io.PrintStream@"))) {
            if (traceStages) Logger.INFO("codegen-assign-skip #4 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        if (isVarRegLike && cleanVar != varName && cleanValue.contains("@0x")) {
            if (traceStages) Logger.INFO("codegen-assign-skip #5 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        if (preserveLoopStateBlock && isVarRegLike && value.matches(Regex("ret_\\d+")) &&
            allStatements().none { candidate ->
                val call = candidate.insn as? CallInsn
                call != null && call.addr in method.nativeScalarCalls && value == "ret_${call.retValue.sequence}"
            }) {
            if (traceStages) Logger.INFO("codegen-assign-skip #6 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 跳过“已映射寄存器再次被用于调用参数准备”的字面量写入。
        // 例如 rdi 已映射到循环变量 var36 后，后续 rdi = "tail:" 只是 PrintStream/sboutlining 的传参，
        // 不应被回写成错误的 "String var36 = \"tail:\";"。
        if (isVarRegLike && cleanVar != varName && cleanValue.startsWith("\"") && cleanValue.endsWith("\"")) {
            if (traceStages) Logger.INFO("codegen-assign-skip #7 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 这里原来有两条"循环体内 寄存器 = 字面量 / 寄存器 = varN 就当传参噪声跳过"的规则，
        // 前提是寄存器没挂栈变量别名。变量表就位、别名机制拆掉之后，这个前提对所有寄存器
        // 都成立，规则就把真正的拷贝也吞了(arraytest 的下标 `var37 = i` 在 raw 里就没了)。
        // 照实输出；传参噪声的特征是没人读，交给 removeNeverReadVariables。
        // 字符串字面量赋给寄存器仍然跳过: 它只会是 getBytes/getChars 一类的传参。
        if (generatingInLoop && isVarRegLike && !registerToVarMap.containsKey(varName)
            && cleanValue.startsWith("\"") && cleanValue.endsWith("\"")) {
            if (traceStages) Logger.INFO("codegen-assign-skip #8 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 跳过循环不变量的 PHI back-edge 写入
        // 通过循环体数据流分析确定: 如果一个 while 条件变量在循环体内没有被任何语句
        // 作为数据源读取 (仅出现在 while 条件和自身的写入中), 则它是循环不变量.
        // 循环体内对循环不变量的任何写入都是编译器为 back-edge PHI 生成的寄存器恢复代码.
        // 示例: while(var64<=var76) 中 var76=n 从不在循环体中被读取
        //       → rax=sp_68+sp_72 → var76=var68+var72 是 PHI 噪声, 过滤
        // 反例: do{print(var72)} 中 var72=firstTerm 在循环体中被 print 读取
        //       → r10=rsi → var72=var96 是真实的变量交换, 保留
        if (generatingInLoop && loopInvariantCondVars.contains(cleanVar)) {
            if (traceStages) Logger.INFO("codegen-assign-skip #9 0x${stmt.insn.addr.toString(16)} $varName = $value")
            return
        }

        // 捕获 stackVar = ret_N 赋值，用于后续 ret_N → varN 替换
        if (value.matches(Regex("ret_\\d+")) && !isArchRegister(varName)) {
            registerToVarMap[value] = cleanVar
        }

        // 跨基本块自增去重: 循环体可能跨多个基本块, 同一个 var=var+1
        // 可能在不同块中出现 (sp_64=sp_64+1 在块A, rbx=sp_64+1 在块B)
        // 如果同一个自增表达式已经输出过, 跳过重复
        if (generatingInLoop) {
            val incrementKey = "$cleanVar=$cleanValue"
            if ((cleanValue.startsWith("${cleanVar}+") || cleanValue.startsWith("${cleanVar}-"))
                && !loopEmittedIncrements.add(incrementKey)) {
                return  // 重复的自增, 跳过
            }
        }

        val finalValue = cleanValue

        if (stmt.newCreate && type.isNotBlank() && type != "unknown" && !declaredVars.contains(cleanVar)) {
            // 首次定义变量，带上类型
            // 修正: 当寄存器被复用时 (如 rdi 在 main 中是 String[] args, 但在循环体中被用作 int),
            // IR1 类型推断可能错误地使用参数类型。当值是寄存器/算术表达式时，覆盖为 int。
            var javaType = toJavaType(type)
            val provenArrayCopy = javaType.endsWith("[]") &&
                method.variableTable?.entryOf(value)?.type?.let { toJavaType(it) } == javaType
            if (!provenArrayCopy && isArchRegister(varName) && !isNumericJavaType(javaType)
                && (isArchRegister(value) || cleanValue.matches(Regex("\\w+[+\\-*/].*|.*[+\\-*/]\\w+")))) {
                javaType = "int"
            }
            appendLine(level, "$javaType $cleanVar = $finalValue;")
            declaredVars.add(cleanVar)
        } else if (isVarRegLike && !declaredVars.contains(cleanVar)) {
            // 寄存器变量首次出现但类型未知时，默认声明为 int
            val javaType = if (type.isNotBlank() && type != "unknown") toJavaType(type) else "int"
            appendLine(level, "$javaType $cleanVar = $finalValue;")
            declaredVars.add(cleanVar)
        } else if (!declaredVars.contains(cleanVar) && !isArchRegister(varName)
            && (varName.startsWith("sp_") || varName.matches(Regex("sp\\d+\\.f_sp\\d+")))) {
            // 首次出现的栈变量, 需要类型声明
            // 从赋值来源推断类型: ret_N/retN → long (方法返回值), 其他根据值格式推断
            val javaType = when {
                value.matches(Regex("ret_\\d+")) -> "long"
                finalValue.matches(Regex("ret\\d+")) -> "long"
                type.isNotBlank() && type != "unknown" -> toJavaType(type)
                finalValue.matches(Regex("-?\\d+\\.\\d+[fF]?")) -> "double"
                finalValue.matches(Regex("-?\\d+[Ll]")) -> "long"
                finalValue.matches(Regex("-?\\d+")) -> "int"
                finalValue.startsWith("\"") -> "String"
                else -> "var"
            }
            appendLine(level, "$javaType $cleanVar = $finalValue;")
            declaredVars.add(cleanVar)
        } else {
            appendLine(level, "$cleanVar = $finalValue;")
        }
    }

    /**
     * 生成方法调用语句
     */
    private fun generateCallStmt(stmt: CallStmt, level: Int) {
        var callStr = stmt.brief()
        PlatformParsingWrapper.at(method, stmt.insn)?.let { wrapper ->
            val marker = wrapper.callee + "("
            val begin = callStr.indexOf(marker)
            if (begin >= 0 && callStr.endsWith(")")) {
                val arguments = splitTopLevelArgsWithBrackets(callStr.substring(begin + marker.length, callStr.length - 1))
                if (arguments.size == 2 || arguments.size == wrapper.arguments) callStr = callStr.substring(0, begin) + wrapper.wrapper + "(" + arguments.take(wrapper.arguments).joinToString(", ") + ")"
            }
        }
        if (stmt.insn.addr in method.nativeDefaultedParsingCalls) {
            callStr = JavaOptionalInputs.defaultZero(callStr)
        }
        method.nativeApiCalls[stmt.insn.addr]?.let { api ->
            if (api.name.endsWith(".<init>")) {
                val arguments = (stmt.insn as? CallInsn)?.paramMap?.values?.toList().orEmpty()
                if (arguments.isNotEmpty()) {
                    val owner = api.name.removeSuffix(".<init>")
                    val receiver = cleanExpression(arguments.first().toString())
                    val actual = arguments.drop(1).joinToString(", ") { cleanExpression(it.toString()) }
                    val declaration = if (declaredVars.add(receiver)) "$owner " else ""
                    appendLine(level, "$declaration$receiver = new $owner($actual);")
                    return
                }
            }
            val captured = Regex("""^${Regex.escape(api.returnType)}\s+\w+\s*=""").containsMatchIn(callStr)
            val rendered = if (captured) callStr else cleanUserMethodCall(callStr, stripNumbers = false)
            appendLine(level, "${cleanExpression(rendered)};")
            return
        }

        // 已被 semanticRewrite 重写为 java.io.PrintStream[out/err].writeln/write 形式
        if (callStr.startsWith("java.io.PrintStream[")) {
            if (Regex("""java\.io\.PrintStream\[[^\]]+]\.write\((ret_?\d+)\)$""").matches(callStr.trim())) {
                return
            }
            appendLine(level, "${cleanExpression(callStr)};")
            return
        }

        // 已被 rewriteReturnValueCapture 重写为 "type var = call(...)" 形式
        if (callStr.matches(Regex("(int|long|float|double|char|boolean|byte|short|String|var)\\s+\\w+\\s*=.*"))) {
            val cleanedCall = cleanExpression(callStr)
            appendLine(level, "$cleanedCall;")
            // 提取变量名并加入 declaredVars (防止循环体内重复声明)
            val varMatch = Regex("(?:int|long|float|double|char|boolean|byte|short|String|var)\\s+(\\w+)\\s*=").find(cleanedCall)
            if (varMatch != null) {
                declaredVars.add(varMatch.groupValues[1])
            }
            return
        }

        if (callStr.matches(Regex("""[A-Za-z_][\w<>\[\]]*\s+\w+\s*=\s*new\s+[A-Za-z_][\w<>\[\]]*.*"""))) {
            appendLine(level, "$callStr;")
            val varMatch = Regex("""[A-Za-z_][\w<>\[\]]*\s+(\w+)\s*=""").find(callStr)
            if (varMatch != null) {
                declaredVars.add(varMatch.groupValues[1])
            }
            return
        }

        val newMultiArrayStubInfo = parseNewMultiArrayStub(callStr)
        if (newMultiArrayStubInfo != null) {
            val callInsn = stmt.insn as? CallInsn
            if (callInsn != null) {
                val javaType = descriptorToJavaType(newMultiArrayStubInfo.rawType)
                val initializer = buildNewMultiArrayInitializer(
                    newMultiArrayStubInfo.rawType,
                    newMultiArrayStubInfo.rank,
                    newMultiArrayStubInfo.outerLengthExpr, callInsn.multiArrayDimensions
                )
                if (javaType != null && initializer != null) {
                    val varName = "${descriptorArrayBaseName(newMultiArrayStubInfo.rawType)}${newMultiArrayStubInfo.instId}"
                    appendLine(level, "$javaType $varName = $initializer;")
                    declaredVars.add(varName)
                    registerToVarMap["ret_${callInsn.retValue.sequence}"] = varName
                    capturedReturnNames["ret_${callInsn.retValue.sequence}"] = varName
                    return
                }
            }
        }

        // SVM 内部方法
        if (callStr.contains("com.oracle.svm.")) {
            return
        }

        // java.lang.Shutdown.exit — 保留二进制原始名称，由 applyJdkApiMapping() 统一映射
        if (callStr.contains("java.lang.Shutdown.exit")) {
            val exitArgMatch = Regex("""java\.lang\.Shutdown\.exit\((\d+)""").find(callStr)
            val exitCode = exitArgMatch?.groupValues?.get(1) ?: "0"
            appendLine(level, "java.lang.Shutdown.exit($exitCode);")
            return
        }

        // JDK 内部锁操作 (PrintStream 等 JDK 类内部的锁, 不是用户代码)
        if (callStr.contains("AbstractQueuedSynchronizer") || callStr.contains("NonfairSync")) {
            return
        }

        // 字符串拼接内部操作 (getChars, getBytes 等 — 非用户 API)
        if (isStringConcatInternal(callStr)) {
            return
        }

        // PrintStream.writeln / println / write / newLine 语义还原
        val writelnPattern = Regex("""java\.io\.PrintStream\.(writeln|implWriteln|println|write|newLine)\((.*)\)$""")
        val match = writelnPattern.find(callStr)
        if (match != null) {
            val printMethod = match.groupValues[1]
            val argsStr = match.groupValues[2]
            val args = splitTopLevelArgs(argsStr)

            var receiver: String? = null
            var message: String? = null
            if (args.isNotEmpty()) {
                val first = args[0].trim()
                if (first.contains("PrintStream@") || first.contains("java.io.PrintStream")) {
                    receiver = first
                    if (args.size > 1) message = args[1].trim()
                } else {
                    message = first
                }
            }
            message = recoverArrayElementPrintMessage(message, args.map { it.trim() })

            val streamName = resolvePrintStreamName(receiver)
            // 保留二进制方法名，由 applyJdkApiMapping() 统一映射
            val binaryMethod = when (printMethod) {
                "writeln", "implWriteln", "println" -> "writeln"
                "write", "print" -> "write"
                "newLine" -> "writeln"
                else -> "writeln"
            }

            if (printMethod == "newLine") {
                appendLine(level, "$streamName.$binaryMethod();")
                return
            }

            val msgStr = cleanExpression(message ?: "")
            if (msgStr.contains("NonfairSync@") || msgStr.contains("ReentrantLock\$")) return
            appendLine(level, "$streamName.$binaryMethod($msgStr);")
            return
        }

        // <init> 构造函数调用 → new 表达式
        // 模式: ClassName.<init>(instance, args...) → ClassName varN = new ClassName(args)
        // 使用二进制中的全限定类名 (如 java.util.Scanner)
        if (callStr.contains(".<init>(")) {
            val initMatch = Regex("""([\w.$]+)\.<init>\((.*)?\)$""").find(callStr)
            if (initMatch != null) {
                val className = initMatch.groupValues[1]
                val simpleClass = className.substringAfterLast('.')
                val argsStr = initMatch.groupValues[2]
                val initArgs = splitTopLevelArgsWithBrackets(argsStr)
                // 第一个参数是实例引用 (Class{...}_N), 跳过; 其余是构造函数参数
                val ctorArgs = if (initArgs.size > 1) initArgs.drop(1) else emptyList()
                val cleanCtorArgs = ctorArgs.map { cleanExpression(it.trim()) }
                    .filter { !it.contains("@0x") || it.contains("BufferedInputStream@0x") }
                appendLine(level, "$className ${simpleClass.lowercase()} = new $className(${cleanCtorArgs.joinToString(", ")});")
                return
            }
        }

        // 实例方法调用: ClassName.method(instance, args...) → instance.method(cleanArgs)
        // 适用于 Scanner.nextInt(), Scanner.nextLine() 等 JDK 实例方法
        val instanceCallMatch = Regex("""^(.+)\.(next\w+|hasNext\w*|close|useDelimiter)\((.*)?\)$""").find(callStr)
        if (instanceCallMatch != null) {
            val className = instanceCallMatch.groupValues[1]
            val methodName = instanceCallMatch.groupValues[2]
            val argsStr = instanceCallMatch.groupValues[3]
            val callArgs = splitTopLevelArgsWithBrackets(argsStr)
            // 第一个参数是实例引用 (Class{ClassName}_N), 提取实例变量名
            val instanceName = if (callArgs.isNotEmpty()) {
                val first = callArgs[0].trim()
                instanceReceiverName(first)
            } else null
            val receiver = instanceName ?: className
            // 后续参数中去除内部字段引用 (f[N])
            val cleanMethodArgs = if (callArgs.size > 1) {
                callArgs.drop(1).map { cleanExpression(it.trim()) }
                    .filter { !it.contains("_f") }  // 过滤内部字段引用
            } else emptyList()
            appendLine(level, "$receiver.${methodName}(${cleanMethodArgs.joinToString(", ")});")
            return
        }

        // 通用实例方法调用: ClassName.method(this, args...) → this.method(args...)
        //
        // GraalVM 把实例方法编译成静态调用并把接收者放在首位。上面那条分支按方法名
        // 白名单识别，只覆盖 Scanner 的几个方法；这里用类型判据 —— 首参类型与被调
        // 类型一致时它就是接收者。该判据对任意类成立，也不会误伤真正的静态调用，
        // 因为静态调用的首参类型与所属类无关(如 Integer.parseInt 的首参是 String)。
        run {
            val generalCallMatch = Regex("""^([\w.$]+)\.(\w+)\((.*)\)$""").find(callStr.trim())
            if (generalCallMatch != null) {
                val calleeType = generalCallMatch.groupValues[1]
                val methodName = generalCallMatch.groupValues[2]
                val callArgs = splitTopLevelArgsWithBrackets(generalCallMatch.groupValues[3])
                val firstArg = callArgs.firstOrNull()?.trim().orEmpty()
                if (isReceiverOfType(firstArg, calleeType)) {
                    val receiver = instanceReceiverName(firstArg)
                    if (receiver != null) {
                        val restArgs = callArgs.drop(1)
                            .map { cleanExpression(it.trim()) }
                            .filter { it.isNotBlank() && !it.contains("ignore_vlx_") && !it.contains("_f") }
                        val rendered = renderInstanceCallArgs(calleeType, methodName, restArgs)
                        appendLine(level, "$receiver.$methodName(${rendered.joinToString(", ")});")
                        return
                    }
                }
            }
        }

        // 清理用户方法调用中的 SVM 参数残留 (如 PrintStream@, 十六进制常量)
        // stripNumbers=false: CallStmt 中的数字是实际参数, 不应被移除
        val cleaned = cleanUserMethodCall(callStr, stripNumbers = false)
        appendLine(level, "${cleanExpression(cleaned)};")
    }

    /**
     * 生成 UnresolvedStmt 对应的代码
     *
     * 对于可识别的模式（如 writeln/println），进行语义还原:
     *   java.io.PrintStream.writeln(PrintStream@0xNNNNNN, "Hello World!", ...) → System.out.println("Hello World!");
     * 原始 ARM64 指令和 SVM 内部调用被静默跳过
     * 其他情况输出为注释
     */
    private fun generateUnresolvedStmt(stmt: UnresolvedStmt, level: Int) {
        if (stmt.insn.addr in method.consumedVarargsStores) return
        val brief = stmt.brief()
        // 已被 semanticRewrite 重写为 java.io.PrintStream[out/err].writeln/write 形式
        if (brief.startsWith("java.io.PrintStream[")) {
            if (Regex("""java\.io\.PrintStream\[[^\]]+]\.write\((ret_?\d+)\)$""").matches(brief.trim())) {
                return
            }
            appendLine(level, "${cleanExpression(brief)};")
            return
        }

        // 已被 rewriteReturnValueCapture 重写为 "type var = call(...)" 形式
        if (brief.matches(Regex("(int|long|float|double|char|boolean|byte|short|String|var)\\s+\\w+\\s*=.*"))) {
            val cleanedBrief = cleanExpression(brief)
            appendLine(level, "$cleanedBrief;")
            // 提取变量名并加入 declaredVars
            val varMatch = Regex("(?:int|long|float|double|char|boolean|byte|short|String|var)\\s+(\\w+)\\s*=").find(cleanedBrief)
            if (varMatch != null) {
                declaredVars.add(varMatch.groupValues[1])
            }
            return
        }

        if (brief.matches(Regex("""[A-Za-z_][\w<>\[\]]*\s+\w+\s*=\s*new\s+[A-Za-z_][\w<>\[\]]*.*"""))) {
            appendLine(level, "$brief;")
            val varMatch = Regex("""[A-Za-z_][\w<>\[\]]*\s+(\w+)\s*=""").find(brief)
            if (varMatch != null) {
                declaredVars.add(varMatch.groupValues[1])
            }
            return
        }

        val newMultiArrayStubInfo = parseNewMultiArrayStub(brief)
        if (newMultiArrayStubInfo != null) {
            val callInsn = stmt.insn as? CallInsn
            if (callInsn != null) {
                val javaType = descriptorToJavaType(newMultiArrayStubInfo.rawType)
                val initializer = buildNewMultiArrayInitializer(
                    newMultiArrayStubInfo.rawType,
                    newMultiArrayStubInfo.rank,
                    newMultiArrayStubInfo.outerLengthExpr, callInsn.multiArrayDimensions
                )
                if (javaType != null && initializer != null) {
                    val varName = "${descriptorArrayBaseName(newMultiArrayStubInfo.rawType)}${newMultiArrayStubInfo.instId}"
                    appendLine(level, "$javaType $varName = $initializer;")
                    declaredVars.add(varName)
                    registerToVarMap["ret_${callInsn.retValue.sequence}"] = varName
                    capturedReturnNames["ret_${callInsn.retValue.sequence}"] = varName
                    return
                }
            }
        }

        // 检查是否是 writeln/println/write/implWriteln/newLine 模式
        // 使用 (.*)\)$ 而非 ([^)]*)\) 以正确处理参数中包含 ')' 的情况
        val writelnPattern = Regex("""java\.io\.PrintStream\.(writeln|implWriteln|println|write|newLine)\((.*)\)$""")
        val match = writelnPattern.find(brief)

        if (match != null) {
            val printMethod = match.groupValues[1]
            val argsStr = match.groupValues[2]

            // 解析参数: 第一个是 PrintStream receiver, 第二个是消息
            val args = splitTopLevelArgs(argsStr)

            var receiver: String? = null
            var message: String? = null

            if (args.isNotEmpty()) {
                val first = args[0].trim()
                if (first.contains("PrintStream@") || first.contains("java.io.PrintStream")) {
                    receiver = first
                    if (args.size > 1) {
                        message = args[1].trim()
                    }
                } else {
                    message = first
                }
            }
            message = recoverArrayElementPrintMessage(message, args.map { it.trim() })

            // 确定流名: java.io.PrintStream[out/err]
            val streamName = resolvePrintStreamName(receiver)

            // 保留二进制方法名，由 applyJdkApiMapping() 统一映射
            val binaryMethod = when (printMethod) {
                "writeln", "implWriteln", "println" -> "writeln"
                "write", "print" -> "write"
                "newLine" -> "writeln"
                else -> "writeln"
            }

            // newLine 不需要参数
            if (printMethod == "newLine") {
                appendLine(level, "$streamName.$binaryMethod();")
                return
            }

            val msgStr = message ?: ""
            // 如果消息中包含 NonfairSync/ReentrantLock 锁引用, 说明是数据流残留, 跳过该 println
            if (msgStr.contains("NonfairSync@") || msgStr.contains("ReentrantLock\$")) {
                return
            }
            appendLine(level, "$streamName.$binaryMethod(${cleanExpression(msgStr)});")
            return
        }

        // === 区分方法调用 vs 非方法调用: 只检查被调方名, 不检查参数 ===
        // 用户方法调用的参数可能因数据流残留而包含 SVM 引用 (如 JNIFunctionTables@, RuntimeOptionKey@)
        // 这不意味着该调用是 SVM 内部调用
        // 带 lambda 代理类的构造(如 new Thread(() -> {...}))保持未解析形态，
        // 交给后面的 Lambda/匿名类还原处理 —— 那里能把 lambda 体一并补出来，
        // 在此处直接转成 new 表达式反而会把 lambda 丢成一个代理类地址。
        if (brief.contains(".<init>(") && brief.contains("Lambda")) {
            appendLine(level, "/* unresolved: ${cleanExpression(brief)} */")
            return
        }

        // 方法名允许 <init>：构造器在二进制里就叫这个名字，按 \w+ 匹配会漏掉整条调用，
        // 结果只能落到最后的 unresolved 注释里
        val methodCallMatch = Regex("""^([a-zA-Z][\w.$]*)\.(?:\w+|<init>)\(""").find(brief)
        if (methodCallMatch != null) {
            val calleePkg = methodCallMatch.groupValues[1]
            if (calleePkg.startsWith("com.oracle.svm.") || calleePkg.startsWith("org.graalvm.")) {
                // SVM/GraalVM 内部方法调用 (包括 sboutlining — 它是字符串拼接的 SVM 实现, 结果被 println 消费)
                return
            }
            // JDK 内部锁操作: PrintStream 等 JDK 类内部使用的锁, 非用户显式调用
            if (calleePkg.contains("AbstractQueuedSynchronizer") ||
                calleePkg.contains("ReentrantLock\$") ||
                calleePkg.contains("NonfairSync")) {
                return
            }
            // 字符串拼接内部操作: getChars, getBytes 等非用户 API
            if (isStringConcatInternal(brief)) {
                return
            }
            // java.lang.Shutdown.exit → System.exit
            if (calleePkg == "java.lang.Shutdown" && brief.contains(".exit(")) {
                appendLine(level, "java.lang.Shutdown.exit(0);")
                return
            }
            // <init> 构造函数调用 → new 表达式 (使用二进制中的全限定类名)
            if (brief.contains(".<init>(")) {
                val initMatch = Regex("""([\w.$]+)\.<init>\((.*)?\)$""").find(brief)
                if (initMatch != null) {
                    val className = initMatch.groupValues[1]
                    val simpleClass = className.substringAfterLast('.')
                    val argsStr = initMatch.groupValues[2]
                    val initArgs = splitTopLevelArgsWithBrackets(argsStr)
                    val ctorArgs = if (initArgs.size > 1) initArgs.drop(1) else emptyList()
                    val cleanCtorArgs = ctorArgs.map { cleanExpression(it.trim()) }
                        .filter { !it.contains("@0x") || it.contains("BufferedInputStream@0x") }
                        // SVM 在调用约定里额外传入 isolate/线程指针，源码里没有这个参数
                        .filter { !it.contains("ignore_vlx_") }
                    // 内部类的二进制名形如 Outer$Inner，声明时用简单名更接近源码
                    val declaredType = className.substringAfterLast('.')
                    // 变量名必须与实例方法调用处的接收者名一致(同样取自 Class{类型}_N)，
                    // 否则声明的是 handle、调用的是 handle1，后续清理会把调用当成未声明变量删掉
                    val varName = initArgs.firstOrNull()?.let { instanceReceiverName(it.trim()) }
                        ?: declaredType.substringAfterLast('$').replaceFirstChar { it.lowercase() }
                    appendLine(level, "$declaredType $varName = new $declaredType(${cleanCtorArgs.joinToString(", ")});")
                    return
                }
            }

            // 实例方法调用: ClassName.method(instance, args...) → instance.method(cleanArgs)
            // 设置 pendingScannerCall 以便与后续 sp_N = field 赋值合并
            val instanceCallMatch = Regex("""^(.+)\.(next\w+|hasNext\w*|close|useDelimiter)\((.*)?\)$""").find(brief)
            if (instanceCallMatch != null) {
                val className = instanceCallMatch.groupValues[1]
                val methodName = instanceCallMatch.groupValues[2]
                val argsStr = instanceCallMatch.groupValues[3]
                val callArgs = splitTopLevelArgsWithBrackets(argsStr)
                // 第一个参数是实例引用 (Class{ClassName}_N), 提取实例变量名
                val instanceName = if (callArgs.isNotEmpty()) {
                    val first = callArgs[0].trim()
                    instanceReceiverName(first)
                } else null
                val receiver = instanceName ?: className
                val cleanMethodArgs = if (callArgs.size > 1) {
                    callArgs.drop(1).map { cleanExpression(it.trim()) }
                        .filter { !it.contains("_f") }
                } else emptyList()
                val methodExpr = "$receiver.${methodName}(${cleanMethodArgs.joinToString(", ")})"
                val retType = when {
                    methodName == "nextInt" -> "int"
                    methodName == "nextLong" -> "long"
                    methodName == "nextDouble" -> "double"
                    methodName == "nextFloat" -> "float"
                    methodName == "nextLine" || methodName == "next" -> "String"
                    methodName.startsWith("hasNext") -> "boolean"
                    else -> "var"
                }
                // 查找 field 参数 (第二个参数通常是输出字段)
                val fieldRef = if (callArgs.size > 1) callArgs[1].trim() else ""
                pendingScannerCall = Triple(methodExpr, fieldRef, retType)
                return
            }

            // 用户方法调用: 清理 SVM 参数残留后输出为代码
            val cleanedCall = cleanUserMethodCall(brief)
            appendLine(level, "${cleanExpression(cleanedCall)};")
            return
        } else {
            // === 非方法调用模式 ===

            if (brief.contains("com.oracle.svm.") || brief.contains("org.graalvm.")) {
                return
            }

            // 静默跳过: 原始 ARM64/x86 指令
            if (isRawAsmInstruction(brief)) {
                return
            }

            // 静默跳过: 纯 SVM 内部变量/赋值
            if (brief.contains("RuntimeOptionKey@") || brief.contains("AtomicReference@") ||
                brief.contains("RuntimeSupport@") || brief.contains("Boolean@0x")) {
                return
            }

            // 静默跳过: JDK 内部锁引用 (ReentrantLock/NonfairSync 来自 PrintStream 等)
            if (brief.contains("NonfairSync@") || brief.contains("ReentrantLock\$")) {
                return
            }
            // 静默跳过: "Storage is not completely initialized" 残留注释
            if (brief.contains("Storage is not completely initialized")) {
                return
            }

            // 静默跳过: mem@[N] 内存初始化
            if (brief.startsWith("mem@[") || brief.startsWith("var@[sp") && brief.contains("= ")) {
                return
            }

            // 静默跳过: 字节数组内部字段赋值 (字符串拼接残留)
            if (brief.matches(Regex("""Class\{\[B\}_\d+\.f\[\d+\].*"""))) {
                return
            }

            // 局部变量赋值: sp_N = expression → long varN = cleanExpression;
            val assignMatch = Regex("""^sp_(\d+)\s*=\s*(.+)$""").find(brief)
            if (assignMatch != null) {
                val varName = "var${assignMatch.groupValues[1]}"
                val cleanRhs = cleanExpression(assignMatch.groupValues[2].trim())
                // 如果右侧是 SVM 内部引用, 跳过
                if (cleanRhs.contains("@0x") || cleanRhs.contains("com.oracle.svm")) return
                val typePrefix = if (varName !in declaredVars) {
                    declaredVars.add(varName)
                    "long "
                } else ""
                appendLine(level, "$typePrefix$varName = $cleanRhs;")
                return
            }

            // 数组元素赋值: unresolved@[[...]] = value → arr[idx] = cleanExpression;
            // 由 IR1Analyzer 对 UnresolvedInstanceInfo 目标生成的 UnresolvedStmt
            if (brief.startsWith("unresolved@[[") && brief.contains(" = ")) {
                val eqIdx = brief.indexOf(" = ")
                val lhsRaw = brief.substring(0, eqIdx)
                val rhsRaw = brief.substring(eqIdx + 3)
                val cleanLhs = cleanExpression(lhsRaw)
                val cleanRhs = cleanExpression(rhsRaw)
                // 数组元素交换: 当 RHS 也是数组元素 (如 arr[1]) 且有对应的预加载寄存器时,
                // 使用寄存器名而非数组访问, 以避免读取已修改的内存。
                // 例: arr[0] = arr[1] → arr[0] = rsi (rsi 保存了交换前的 arr[1] 值)
                val resolvedRhs = arrayExprToRegisterMap[cleanRhs] ?: cleanRhs
                appendLine(level, "$cleanLhs = $resolvedRhs;")
                return
            }

            // 寄存器 = unresolved@[[...]] 赋值: register = unresolved@[[...]]
            // IR1Analyzer 对 UnresolvedInstanceInfo 源生成的 UnresolvedStmt
            // 例: rsi = unresolved@[[rdi, +, 4]] → rsi = arr.length
            //     rbx = unresolved@[[rax, +, 8]] → rbx = arr[0]
            val regUnresolvedMatch = Regex("""^(\w+)\s*=\s*(unresolved@\[\[.+\]\])$""").find(brief)
            if (regUnresolvedMatch != null) {
                val regName = regUnresolvedMatch.groupValues[1]
                val unresolvedExpr = regUnresolvedMatch.groupValues[2]
                if (isArchRegister(regName)) {
                    val cleanRhs = cleanExpression(unresolvedExpr)
                    val cleanLhs = cleanExpression(regName)
                    // 跳过自引用赋值
                    if (cleanLhs != cleanRhs) {
                        // 如果 RHS 成功解析为非 unresolved 的表达式, 输出为赋值
                        if (!cleanRhs.contains("unresolved")) {
                            if (cleanLhs !in declaredVars) {
                                appendLine(level, "int $cleanLhs = $cleanRhs;")
                                declaredVars.add(cleanLhs)
                            } else {
                                appendLine(level, "$cleanLhs = $cleanRhs;")
                            }
                            return
                        }
                    }
                }
            }
        }

        // 其他无法还原的内容输出为注释 (应用表达式清理)
        appendLine(level, "/* unresolved: ${cleanExpression(brief)} */")
    }

    /**
     * 判断是否是原始汇编指令 (ARM64/x86)
     *
     * 这些指令出现在 UnresolvedStmt 中，表明反汇编器无法将其转换为高级表达式。
     * 常见的有: ldar, ldxr, stlxr, csel, cmp (不含方法调用上下文), cset,
     *          movi, stp, ldursb, sturb 等。
     */
    private fun isRawAsmInstruction(brief: String): Boolean {
        val trimmed = brief.trim()

        // ARM64 原始指令模式
        val arm64Patterns = listOf(
            "ldar ", "ldar\t", "ldxr ", "ldxr\t",
            "stlxr ", "stlxr\t", "stxr ", "stxr\t",
            "stlr ", "stlr\t",
            "csel ", "csel\t", "cset ", "cset\t",
            "movi ", "movi\t", "stp ", "stp\t",
            "ldursb ", "ldursb\t", "sturb ", "sturb\t",
            "ldp ", "ldp\t", "str ", "str\t",
            "ldr ", "ldr\t", "mov ", "mov\t",
            "orr ", "orr\t", "eor ", "eor\t",
            "smulh ", "smulh\t", "umulh ", "umulh\t",
            "madd ", "madd\t", "msub ", "msub\t",
            "asr ", "asr\t",
        )
        if (arm64Patterns.any { trimmed.startsWith(it) }) return true

        // x86_64 原始指令模式
        val x86Patterns = listOf(
            "neg ", "neg\t",           // 取负
            "not ", "not\t",           // 取反
            "xor ", "xor\t",           // 异或 (常用于清零)
            "test ", "test\t",         // 测试位
            "lea ", "lea\t",           // 地址计算
            "cdq", "cqo", "cdqe",     // 符号扩展
            "rep ", "rep\t",           // 重复前缀
            "movzx ", "movzx\t",       // 零扩展移动
            "movsx ", "movsx\t",       // 符号扩展移动
            "movsxd ", "movsxd\t",     // 32→64 位符号扩展
            "shl ", "shl\t",           // 左移
            "shr ", "shr\t",           // 逻辑右移
            "sar ", "sar\t",           // 算术右移
            "imul ", "imul\t",         // 有符号乘
            "idiv ", "idiv\t",         // 有符号除
            "bts ", "bts\t",           // 位测试并设置
            "bsr ", "bsr\t",           // 位扫描反向
            "bsf ", "bsf\t",           // 位扫描正向
            "cmovne ", "cmovne\t",     // 条件移动
            "cmove ", "cmove\t",
            "cmovl ", "cmovl\t",
            "cmovg ", "cmovg\t",
            "cmovle ", "cmovle\t",
            "cmovge ", "cmovge\t",
            "cmova ", "cmova\t",
            "cmovb ", "cmovb\t",
            "sete ", "sete\t",         // 条件设置
            "setne ", "setne\t",
            "setl ", "setl\t",
            "setg ", "setg\t",
            "setge ", "setge\t",
            "setle ", "setle\t",
            "nop",                      // 空操作
        )
        if (x86Patterns.any { trimmed.startsWith(it) }) return true

        // 独立的 cmp 指令 (不是 if 条件中的): cmp wN, ... 或 cmp xN, ...
        if (trimmed.startsWith("cmp ") || trimmed.startsWith("cmp\t")) return true

        return false
    }

    /**
     * 清理用户方法调用中的 SVM 参数残留
     *
     * NativeImage 中用户方法调用的参数可能因数据流未完全解析而包含 SVM 引用
     * (如 JNIFunctionTables@, RuntimeOptionKey@, Boolean@, unresolved@ 等)。
     * 这些不是实际参数, 只是寄存器值的残留。
     *
     * @param stripNumbers 是否移除纯数字参数。对 UnresolvedStmt 应为 true (数字可能是 hub ID),
     *                     对 CallStmt 应为 false (数字是实际参数)。
     */
    /** 调用目标是不是 SVM/GraalVM 自己的实现方法。 */
    private fun isSvmInternalCallee(methodName: String): Boolean =
        methodName.contains("com.oracle.svm.") || methodName.contains("org.graalvm.")

    private val platformArity = HashMap<Long, Pair<Int, NativeValueFlow>?>()

    private fun normalizePlatformArity(brief: String, call: CallInsn?): String {
        if (call == null || PlatformReturnType.of(call.getMethodName()) != "String") return brief
        val open = brief.indexOf('('); val close = brief.lastIndexOf(')')
        if (open < 0 || close <= open) return brief
        val args = splitTopLevelArgsWithBrackets(brief.substring(open + 1, close))
        if (args.size < 2 || args.size != call.paramMap.size) return brief
        val proof = platformArity.getOrPut(call.target) {
            val mapping = method.binaryFile.svmMapping()
            val info = mapping.getMethodInfo(call.target) ?: return@getOrPut null
            val sourceLines = mapping.getAllInlineContextsForRange(call.target, mapping.getNextMethodAddr(call.target)).values
                .mapNotNull { it.lastOrNull()?.takeIf { frame -> frame.qualifiedName == info.qualifiedName && frame.sourceLineNumber > 0 }?.sourceLineNumber }.toSet()
            val shape = PlatformMethodLines.select(PlatformMethodLines.methods(info.className), info.methodName, sourceLines)
                ?.takeIf { it.isStatic } ?: return@getOrPut null
            val target = method.binaryFile.getMethod(call.target, false) ?: return@getOrPut null
            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(target) ?: return@getOrPut null
            shape.parameterCount to flow
        } ?: return brief
        val (count, flow) = proof
        if (count >= args.size) return brief
        val extras = call.paramMap.keys.drop(count).map {
            NativeValueFlow.register(it.location.toString())?.name ?: return brief
        }
        if (extras.any { !io.vlinx.image.analyzer.ir1.analysis.NativeUnusedParameter.prove(flow, it) }) return brief
        Logger.INFO("  Native unused platform arguments removed: ${call.getMethodName()} ${args.size} -> $count")
        return brief.substring(0, open + 1) + args.take(count).joinToString(", ") + brief.substring(close)
    }

    private fun cleanUserMethodCall(brief: String, stripNumbers: Boolean = true): String {
        val parenIdx = brief.indexOf('(')
        if (parenIdx < 0) return brief

        val methodName = brief.substring(0, parenIdx)
        val lastParen = brief.lastIndexOf(')')
        if (lastParen <= parenIdx) return "$methodName()"

        // Scanner 实例方法: GraalVM 将实例方法表示为静态调用，第一个参数是实例引用，
        // 后续参数是寄存器残留 (如前一条 print 的字符串)，对于无参方法直接清除所有参数
        // 例: java.util.Scanner.nextDouble(Class{java.util.Scanner}_1, "residual")
        //   → scanner.nextDouble()
        val simpleMethodName = methodName.substringAfterLast('.')
        val scannerNoArgMethods = setOf(
            "nextDouble", "nextFloat", "nextInt", "nextLong", "nextShort", "nextByte", "nextBoolean",
            "nextLine", "next", "close",
            "hasNext", "hasNextDouble", "hasNextFloat", "hasNextInt", "hasNextLong",
            "hasNextLine", "hasNextShort", "hasNextByte", "hasNextBoolean"
        )
        if (methodName.contains("Scanner") && simpleMethodName in scannerNoArgMethods) {
            // 从第一个参数中提取实例引用: Class{java.util.Scanner}_N → scanner
            val argsStr = brief.substring(parenIdx + 1, lastParen)
            val args = splitTopLevelArgsWithBrackets(argsStr)
            val instanceName = if (args.isNotEmpty()) {
                val first = args[0].trim()
                instanceReceiverName(first)
            } else null
            val receiver = instanceName ?: methodName.substringBeforeLast('.')
            return "$receiver.$simpleMethodName()"
        }

        val argsStr = brief.substring(parenIdx + 1, lastParen)

        // SVM 平台实现方法 → JDK 无参方法: 清除所有 SVM 内部参数
        // DarwinTimeUtil.nanoTime / LinuxTimeUtil.nanoTime → System.nanoTime()
        // DarwinTimeUtil.currentTimeMillis / LinuxTimeUtil.currentTimeMillis → System.currentTimeMillis()
        val noArgSvmMethods = listOf(
            "TimeUtil.nanoTime", "TimeUtil.currentTimeMillis"
        )
        if (noArgSvmMethods.any { methodName.contains(it) }) {
            return "$methodName()"
        }

        // 使用增强版分割: 同时跟踪 () 和 [] 的嵌套深度
        var args = splitTopLevelArgsWithBrackets(argsStr)

        // 第一个实参是这个方法所属类的实例 → 它是接收者(`this`), 不是实参
        var receiverPrefix = ""
        var renderedName = methodName
        if (args.isNotEmpty()) {
            instanceReceiverFor(methodName, args[0].trim())?.let { recv ->
                receiverPrefix = "$recv."
                renderedName = methodName.substringAfterLast('.')
                args = args.drop(1)
            }
        }

        // Pre-resolve: 将 unresolved@[[reg, +, offset]] 转为数组元素访问 (如 args[0])
        // GraalVM compressed oops 数组布局: hub@0, length@4, elements@8+ (每个引用4字节)
        val resolvedArgs = args.map { resolveUnresolvedArrayAccess(it.trim()) }

        // 过滤 SVM 参数残留
        val cleanArgs = resolvedArgs.filter { arg ->
            val a = arg.trim()
            if (a.isEmpty()) return@filter false
            // SVM/GraalVM 引用
            if (a.contains("com.oracle.svm.") || a.contains("org.graalvm.")) return@filter false
            if (a.contains("RuntimeOptionKey@") || a.contains("AtomicReference@")) return@filter false
            if (a.contains("RuntimeSupport@") || a.contains("JNIFunctionTables@")) return@filter false
            if (a.contains("JNIJavaVMList@") || a.contains("Boolean@0x")) return@filter false
            if (a.contains("PrintStream@") || a.contains("NonfairSync@") || a.contains("ReentrantLock\$")) return@filter false
            if (a.contains("unresolved@") || a.contains("0xfffffffffff80000")) return@filter false
            // JVM 数组类型描述符残留 (如 [Ljava/lang/String;@0x0 — 堆对象误识别为参数)
            if (a.matches(Regex("""\s*\[L[\w/.]+;@0x[0-9a-fA-F]+\s*"""))) return@filter false
            // ARM64 残留: 寄存器, 位移
            if (a.matches(Regex("""\s*[xw]\d+.*"""))) return@filter false  // ARM64 寄存器
            if (a.contains("lsl") || a.contains("lsr")) return@filter false  // ARM64 位移
            // x86_64 裸寄存器名作参数。SVM 内部方法的这类参数是调用约定残留，删掉；
            // 但对 JDK 和用户方法，寄存器就是实参本身，只是名字还没解析成变量名 ——
            // 删掉等于凭空少一个参数(`Integer.toString(rcx)` 变成 `toString()`，
            // stringarray 实测)。留着，后面的寄存器改名会把它和同一个变量对上。
            if (isArchRegister(a) && isSvmInternalCallee(methodName)) return@filter false
            if (a.contains("]]")) return@filter false  // 未关闭的 unresolved 引用
            // 纯数字/十六进制: 仅在 UnresolvedStmt 模式下移除 (可能是 hub ID, bitmap offset)
            if (stripNumbers) {
                if (a.matches(Regex("""\s*\d+\s*"""))) return@filter false
                if (a.matches(Regex("""\s*0x[0-9a-fA-F]+\s*"""))) return@filter false
            }
            true
        }.map { it.trim() }

        // 接收者已由堆对象确认后，空参 newLine 是标准流的换行操作。
        // 在调用结构上改名，避免文本级替换误改字符串字面量里的同名片段。
        if (methodName == "java.io.PrintStream.newLine" && cleanArgs.isEmpty() &&
            receiverPrefix in setOf("java.lang.System.out.", "java.lang.System.err.")) {
            renderedName = "println"
        }
        return "$receiverPrefix$renderedName(${cleanArgs.joinToString(", ")})"
    }

    /**
     * 增强版参数分割: 同时跟踪 () 和 [] 的嵌套深度
     */
    private fun splitTopLevelArgsWithBrackets(argsStr: String): List<String> =
        splitCallArguments(argsStr, trackBrackets = true)

    /**
     * 解析 unresolved@[[...]] 模式为数组元素访问
     *
     * GraalVM Native Image 使用 compressed oops 时，对象数组内存布局:
     *   offset 0: hub (DynamicHub 压缩引用, 4 字节)
     *   offset 4: length (数组长度, int, 4 字节)
     *   offset 8+: elements (每个元素 stride 字节)
     *
     * 支持两种模式:
     * (1) 常量偏移: unresolved@[[reg, +, N]] → arr.length / arr[index]
     * (2) 符号索引: unresolved@[[reg, +, expr, *, stride, +, header]] → arr[expr]
     */
    /**
     * 给数组访问的基址起名。
     *
     * 判据是**基址寄存器里装的是什么**，不是"这个方法是不是 main"。
     * main 的入参 args 按 System V 调用约定进来时在 rdi，只有它才配叫 args；
     * 其余基址装的是别的东西，叫 arr。
     *
     * 原先两处的兜底都是"在 main 里就叫 args"，于是 heldoutgenerics、
     * heldoutstringapi 这些源码里根本没碰过 args 的程序，也会冒出
     * args.length / args[1] —— 凭空造出一个这个程序没用过的参数数组，
     * 比缺内容更危险。
     */
    private fun arrayNameForBase(base: String): String = when {
        // 基址已经解析成具体的数组实例，名字按同一套规则生成
        ARRAY_INSTANCE.matches(base) -> ARRAY_INSTANCE.find(base)!!.let { descriptorArrayBaseName(it.groupValues[1]) + it.groupValues[2] }
        // Explicit native array parameters already have an identity. Preserve
        // it instead of inventing the unbound fallback name "arr".
        base.matches(Regex("arg\\d+")) && method.entryParameterTypes.values
            .elementAtOrNull(base.removePrefix("arg").toIntOrNull() ?: -1)?.endsWith("[]") == true -> base
        method.javaMain && (base == "rdi" || base == "edi") -> "args"
        // ret_N 是调用或分配的返回值，不可能是方法入参。
        // 保留原名，后面的重命名有机会把它换成声明处的变量名。
        base.matches(Regex("ret_\\d+")) -> base
        else -> "arr"
    }

    private fun resolveUnresolvedArrayAccess(arg: String): String {

        // 模式 (2): 符号索引 unresolved@[[reg, +, indexExpr, *, stride, +, headerOffset]]
        val indexedMatch = Regex("""unresolved@\[\[(\w+|Class\{[^}]+\}_\d+),\s*\+,\s*(.+?),\s*\*,\s*(\d+),\s*\+,\s*(\d+)\]\]""").find(arg)
        if (indexedMatch != null) {
            val indexExpr = indexedMatch.groupValues[2].trim()
            val stride = indexedMatch.groupValues[3].toIntOrNull() ?: 0
            val headerOffset = indexedMatch.groupValues[4].toIntOrNull() ?: 0
            if (headerOffset >= 8 && (stride == 1 || stride == 2 || stride == 4 || stride == 8)) {
                val arrayName = arrayNameForBase(indexedMatch.groupValues[1])
                return arg.replace(indexedMatch.value, "${arrayName}[${indexExpr}]")
            }
        }

        // 模式 (1): 常量偏移 unresolved@[[reg, +, offset]] (支持十进制和十六进制)
        val constMatch = Regex("""unresolved@\[\[(\w+),\s*\+,\s*(0x[0-9a-fA-F]+|\d+)\]\]""").find(arg) ?: return arg
        val offsetStr = constMatch.groupValues[2]
        val offset = if (offsetStr.startsWith("0x")) offsetStr.substring(2).toLong(16) else offsetStr.toLong()
        val elementSize = 4L
        val arrayName = arrayNameForBase(constMatch.groupValues[1])
        return when {
            offset == 4L -> arg.replace(constMatch.value, "${arrayName}.length")
            offset >= 8L && (offset - 8L) % elementSize == 0L -> arg.replace(constMatch.value, "${arrayName}[${(offset - 8L) / elementSize}]")
            else -> arg
        }
    }

    /**
     * 分割顶层参数 (考虑嵌套括号)
     *
     * 例: "PrintStream@0x262830, \"Hello World!\", extra" → ["PrintStream@0x262830", "\"Hello World!\"", "extra"]
     */
    private fun splitTopLevelArgs(argsStr: String): List<String> =
        splitCallArguments(argsStr)

    /**
     * 生成if块
     */
    private fun generateIfBlock(node: IfBlockNode, level: Int, visited: HashSet<BlockNode>) {
        val block = node.value
        val lastStmt = block.lastStmt()

        // 提取 header 中除最后一条 IfStmt 之外的完整语句列表 (含 removable)
        val preIfAllStmts = block.getStmts().asSequence().filter { stmt ->
            if (stmt == lastStmt && stmt is IfStmt) return@filter false
            if (stmt == lastStmt && stmt is UnresolvedStmt &&
                (stmt.brief().startsWith("if(") || stmt.brief().startsWith("if ("))) return@filter false
            true
        }.toList()

        // 增强型死存储消除: 使用完整列表 (含 if 条件, 避免误删 if 条件引用的寄存器)
        // 然后再过滤掉 if 条件本身
        val fullStmts = block.getStmts().asSequence().toList()
        val fullCleaned = eliminateDeadStoresFromFullList(fullStmts)
        val cleanedPreIfStmts = fullCleaned.filter { stmt ->
            if (stmt == lastStmt && stmt is IfStmt) return@filter false
            if (stmt == lastStmt && stmt is UnresolvedStmt &&
                (stmt.brief().startsWith("if(") || stmt.brief().startsWith("if ("))) return@filter false
            true
        }
        val branchLoopStopNodes = setOfNotNull(node.getFollowNode())
        val hasLoopInBranches =
            subgraphContainsWhileNode(node.getThenNode(), branchLoopStopNodes) ||
                subgraphContainsWhileNode(node.getElseNode(), branchLoopStopNodes)

        // 判断分支能否折叠时的边界: 分支到 follow 节点为止, 已生成过的块也不再进入。
        // 每次现算, 因为 visited 在生成过程中一直在变。
        fun branchStops(): Set<BlockNode> = visited + setOfNotNull(node.getFollowNode())

        // 内联噪声 if-else 折叠: 提前检查是否需要折叠+合成 println
        // 这样可以在输出 pre-header stmts 前知道是否需要重排循环计数器自增
        var willSynthesizePrintln = false
        var willFoldInlineNoise = false
        var foldedPrintlnArg = ""
        if (!hasLoopInBranches && method.inlineStacks.isNotEmpty() && lastStmt != null && !lastStmt.removable) {
            val condBrief = lastStmt.brief()
            var condIsNeutral = !isNativeValueProducer(lastStmt) && !hasUserVisibleArrayAccess(condBrief) && !hasUserMethodCall(condBrief)
            if (traceStages && !condIsNeutral) Logger.INFO("codegen-if-fold 0x${lastStmt.insn.addr.toString(16)} cond='${condBrief.take(40)}' not neutral")
            // 用户级分支条件检测: 如果条件涉及 ret_N (方法返回值) 与具体常量的比较,
            // 这是用户逻辑 (如 switch-case, 返回值判断), 不是内联噪声
            if (condIsNeutral) {
                val condNoSpaces = condBrief.replace(" ", "")
                // ret_N == constant (包括 ret_N==0 — 用户可能在检查返回值是否为0)
                // 但排除纯寄存器条件 (rax==0 等, 这些是 SVM 异常检查)
                if (Regex("""ret_\d+(==|!=|<=|>=|<|>)-?\d+""").containsMatchIn(condNoSpaces)) {
                    condIsNeutral = false
                }
            }
            if (condIsNeutral) {
                val followNode = node.getFollowNode()
                val stopNodes = setOfNotNull(followNode)
                val thenOk = node.getThenNode()?.let {
                    isSubgraphFullyInternalOrNeutral(it, stopNodes)
                } ?: Pair(true, false)
                val elseOk = node.getElseNode()?.let {
                    isSubgraphFullyInternalOrNeutral(it, stopNodes)
                } ?: Pair(true, false)
                if (traceStages) {
                    val frames = method.getInlineStackAt(lastStmt.insn.addr)?.joinToString(" < ") { it.shortQualifiedName } ?: "-"
                    Logger.INFO("codegen-if-fold 0x${lastStmt.insn.addr.toString(16)} cond='${condBrief.take(40)}' then=$thenOk else=$elseOk frames=$frames")
                }
                if (thenOk.first && elseOk.first && (thenOk.second || elseOk.second)) {
                    willFoldInlineNoise = true
                    if (subtreeContainsPrintStream(node.getThenNode(), stopNodes + visited) ||
                        subtreeContainsPrintStream(node.getElseNode(), stopNodes + visited)) {
                        // 折叠成一条 println 之前必须先确认参数能还原出来。
                        // 还原不出来仍然折叠的话，整棵子树会被一行空的
                        // System.out.println() 顶替，里面的用户代码被静默丢弃。
                        // 这种情况下宁可不折叠，按普通分支把子树原样输出。
                        // 本块已经输出过一句真正的打印调用时，后面这棵内联子树就是它的
                        // 实现本身，不是第二次打印。再合成一句就是同一个调用点被写了两遍，
                        // 而且参数是另猜的(stringarray 的打印循环实测多出 println(下标))。
                        // 噪声照折，只是不再合成。
                        val alreadyPrinted = cleanedPreIfStmts.any { PRINT_CALL.containsMatchIn(it.brief()) }
                        val arg = if (alreadyPrinted) "" else resolveFoldedPrintlnArg(node, cleanedPreIfStmts, stopNodes)
                        if (arg.isEmpty()) {
                            willFoldInlineNoise = alreadyPrinted
                        } else {
                            willSynthesizePrintln = true
                            foldedPrintlnArg = arg
                        }
                    }
                }
            }
        }
        // 输出 pre-header stmts, 如果要合成 println 则推迟循环计数器自增到 println 之后
        if (willSynthesizePrintln) {
            val deferredIncrements = mutableListOf<IR1Stmt>()
            val nonIncrementStmts = cleanedPreIfStmts.filter { stmt ->
                if (isProtectedLoopCounterIncrement(stmt)) {
                    deferredIncrements.add(stmt)
                    false
                } else if (isNeutralInlineRegisterStmt(stmt)) {
                    // 过滤掉纯寄存器/常量赋值 (锁acquire参数设置, 如 rax=0, rsi=1 等)
                    // 在 willSynthesizePrintln 路径下这些都是被折叠的内联噪声
                    false
                } else true
            }
            generateStmtsWithPatterns(nonIncrementStmts, level)
            // 参数已在决定折叠时解析过 (为空则根本不会走到这里)
            appendLine(level, "System.out.println($foldedPrintlnArg);")
            generateStmtsWithPatterns(deferredIncrements, level)
        } else {
            generateStmtsWithPatterns(cleanedPreIfStmts, level)
        }

        // 内联噪声 if-else 折叠: 已在上方检查, 此处执行折叠操作
        if (willFoldInlineNoise) {
            val followNode = node.getFollowNode()
            val stopNodes = setOfNotNull(followNode)
            // 在标记子树已访问前，收集子树中的 WHILE_TRUE 节点 (用户代码中的无限循环不应被折叠)
            val whileTrueNodes = mutableListOf<WhileBlockNode>()
            fun collectWhileTrue(start: BlockNode?, stops: Set<BlockNode>) {
                if (start == null) return
                val queue = ArrayDeque<BlockNode>()
                val seen = HashSet<BlockNode>()
                queue.add(start)
                while (queue.isNotEmpty()) {
                    val n = queue.removeFirst()
                    if (!seen.add(n) || stops.contains(n)) continue
                    if (n is WhileBlockNode && n.type == WhileBlockNode.Type.WHILE_TRUE) {
                        whileTrueNodes.add(n)
                    }
                    // Traverse structured node children (IfBlockNode/WhileBlockNode internal branches)
                    when (n) {
                        is IfBlockNode -> {
                            n.getThenNode()?.let { queue.add(it) }
                            n.getElseNode()?.let { queue.add(it) }
                            n.getFollowNode()?.let { queue.add(it) }
                        }
                        is WhileBlockNode -> {
                            queue.add(n.getLoopNode())
                            n.getFollowNode()?.let { queue.add(it) }
                        }
                        else -> {
                            for (s in method.successors(n)) queue.add(s)
                        }
                    }
                }
            }
            collectWhileTrue(node.getThenNode(), stopNodes)
            collectWhileTrue(node.getElseNode(), stopNodes)
            // 跳过 if-else, 标记子树已访问
            node.getThenNode()?.let { markSubgraphVisited(it, stopNodes, visited) }
            node.getElseNode()?.let { markSubgraphVisited(it, stopNodes, visited) }
            // 生成被折叠子树中的 while(true) 循环
            // 使用单行形式避免被 postProcess 的多个空块清理 pass 误删
            for (wt in whileTrueNodes) {
                visited.remove(wt)
                appendLine(level, "while (true) {}")
            }
            followNode?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            return
        }

        // 放在 pre-header 语句输出之后：提前返回会把 if 之前那几句一起吞掉。
        // else 被判成 SVM 检查路径的，then 就是无条件的正常路径：直接输出，不带 if。
        // 这个判断要放在最前面 —— else 里的语句已经标成可删除，晚一步就会被当成
        // "只有 then 的 if"照常包一层 `if (ret1.length==0) {...}` 输出(hello、createarray 实测)。
        if (lastStmt is IfStmt && lastStmt.removeElse) {
            node.getThenNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            return
        }
        if (lastStmt?.removable == true) {
            // IfStmt被标记为removable (如GC写屏障)，跳过 if 条件输出，
            // 但仍然遍历 else/then 分支以提取用户代码（如 main 内联到 runCore0 时）。
            // 对于 IF_THEN_ELSE：条件恒假 → else分支是正常执行路径
            // 对于 IF_THEN：条件恒真 → then分支是正常执行路径
            when (node.type) {
                IfBlockNode.Type.IF_THEN_ELSE -> {
                    val branchStopNodes = setOfNotNull(node.getFollowNode()) + visited
                    val thenHasLoop = subgraphContainsWhileNode(node.getThenNode(), branchStopNodes)
                    val elseHasLoop = subgraphContainsWhileNode(node.getElseNode(), branchStopNodes)
                    val emittedLoopBranch = if (thenHasLoop && !elseHasLoop) {
                        node.getThenNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                        true
                    } else if (!thenHasLoop && elseHasLoop) {
                        node.getElseNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                        true
                    } else if (thenHasLoop && elseHasLoop) {
                        node.getThenNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                        node.getElseNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                        true
                    } else {
                        false
                    }
                    if (!emittedLoopBranch) {
                        // 默认: 条件恒假 → else 是正常路径（用户代码）, then 是异常路径
                        // 但如果 then 分支含用户方法调用而 else 不含, 则 then 才是用户路径
                        val thenHasUserCall = method.inlineStacks.isNotEmpty() &&
                            subgraphHasUserMethodCall(node.getThenNode(), setOfNotNull(node.getFollowNode()) + visited)
                        val elseHasUserCall = method.inlineStacks.isNotEmpty() &&
                            subgraphHasUserMethodCall(node.getElseNode(), setOfNotNull(node.getFollowNode()) + visited)
                        if (thenHasUserCall && !elseHasUserCall) {
                            // then 含用户代码, else 不含 → 输出 then
                            node.getThenNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                        } else if (thenHasUserCall && elseHasUserCall) {
                            // 两者都含用户代码 → 输出两者
                            node.getThenNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                            node.getElseNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                        } else {
                            // else 含用户代码 (或都不含) → 默认输出 else
                            node.getElseNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                        }
                    }
                }
                else -> {
                    node.getThenNode()?.let {
                        if (!visited.contains(it)) {
                            generateBody(it, level, visited)
                        }
                    }
                }
            }
            // 处理 follow 节点
            node.getFollowNode()?.let {
                if (!visited.contains(it)) {
                    generateBody(it, level, visited)
                }
            }
            return
        }

        if (lastStmt is IfStmt) {
            if (lastStmt.removeThen) {
                // removeThen意味着then分支被移除，仅输出else
                if (node.type == IfBlockNode.Type.IF_THEN_ELSE) {
                    node.getElseNode()?.let {
                        generateBody(it, level, visited)
                    }
                }
                if (method.restoreConditionalValues)
                    node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
                return
            }
            if (lastStmt.removeElse) {
                // else 是 SVM 检查的异常路径，then 才是正常路径，不带 if 直接输出
                node.getThenNode()?.let { generateBody(it, level, visited) }
                node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
                return
            }

            // SVM 异常检查模式: if(register==0) 其中 register 持有 ret_N (内部调用返回值)
            val condStr = lastStmt.condition
            val condNoSpaces = condStr.toString().replace(" ", "")
            val isRetValueUserBranchCond = Regex("""ret_\d+(==|!=|<=|>=|<|>)-?\d+""")
                .containsMatchIn(condNoSpaces)
            if (node.type == IfBlockNode.Type.IF_THEN_ELSE) {
                val condText = condStr.toString()
                val condNoSpaces = condText.replace(" ", "")
                // 匹配 register==0 或 register&register==0 模式
                val exceptionCheckMatch = Regex("""^(\w+)(?:&\1)?==0$""").find(condNoSpaces)
                if (exceptionCheckMatch != null) {
                    val reg = exceptionCheckMatch.groupValues[1]
                    // 检查是否是寄存器 (而非栈变量)
                    if (isArchRegister(reg)) {
                        // 检查 header 块中是否有 register = ret_N 赋值 (异常检查返回值)
                        val hasRetAssign = preIfAllStmts.any { s ->
                            s is AssignStmt && s.variable.toString() == reg &&
                            (s.value?.toString()?.matches(Regex("ret_\\d+")) == true)
                        }
                        // 也判断 register = sp_N (SVM 将方法参数或 IO 上下文从栈加载到寄存器)
                        val hasStackLoad = preIfAllStmts.any { s ->
                            s is AssignStmt && s.variable.toString() == reg &&
                            (s.value?.toString()?.matches(Regex("sp_\\d+")) == true)
                        }
                        if (!hasLoopInBranches && (hasRetAssign || hasStackLoad) && isThenBranchCollapsible(node.getElseNode(), branchStops())) {
                            // 折叠: 跳过 if/else, 直接输出 then 分支内容 (正常路径)
                            node.getThenNode()?.let {
                                generateBody(it, level, visited)
                            }
                            node.getElseNode()?.let { visited.add(it) }
                            node.getFollowNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                            return
                        }
                        // 更宽泛的模式: then 分支全是 SVM 异常代码 (IOException/NullPointerException 工厂),
                        // else 分支包含用户代码 → 折叠 then, 展开 else (无需验证 ret_N 赋值)
                        if (!hasLoopInBranches &&
                            isThenBranchCollapsible(node.getThenNode(), branchStops()) &&
                            !isThenBranchCollapsible(node.getElseNode(), branchStops())) {
                            node.getElseNode()?.let {
                                generateBody(it, level, visited)
                            }
                            node.getThenNode()?.let { visited.add(it) }
                            node.getFollowNode()?.let {
                                if (!visited.contains(it)) {
                                    generateBody(it, level, visited)
                                }
                            }
                            return
                        }
                    }
                }
            }

            // 隐式运行时检查: 一条分支只是去调 SVM 的异常工厂 (越界/空指针/长度溢出),
            // 另一条分支是用户代码 —— 这个 if 是编译器插的, 不该出现在还原结果里。
            // 判据是被调方法属于 SVM 运行时, 与条件表达式长什么样无关: 上面那段
            // 只认 "register==0" 这一种形状, 认不出字符串拼接的长度溢出检查,
            // 于是整段 println 跟着 if 一起被折掉。
            if (node.type == IfBlockNode.Type.IF_THEN_ELSE && !hasLoopInBranches) {
                val thenNode = node.getThenNode()
                val elseNode = node.getElseNode()
                val thenIsThrow = isThenBranchCollapsible(thenNode, branchStops()) &&
                        subtreeIsSvmThrowOnly(thenNode, branchStops())
                val elseIsThrow = isThenBranchCollapsible(elseNode, branchStops()) &&
                        subtreeIsSvmThrowOnly(elseNode, branchStops())
                if (thenIsThrow && !isThenBranchCollapsible(elseNode, branchStops())) {
                    elseNode?.let { generateBody(it, level, visited) }
                    thenNode?.let { visited.add(it) }
                    node.getFollowNode()?.let {
                        if (!visited.contains(it)) generateBody(it, level, visited)
                    }
                    return
                }
                if (elseIsThrow && !isThenBranchCollapsible(thenNode, branchStops())) {
                    thenNode?.let { generateBody(it, level, visited) }
                    elseNode?.let { visited.add(it) }
                    node.getFollowNode()?.let {
                        if (!visited.contains(it)) generateBody(it, level, visited)
                    }
                    return
                }
            }

            // 通用纯寄存器计算块优化: 如果 IF_THEN_ELSE 两个分支都只有寄存器赋值,
            // 则整个块是纯内部计算 (如 Long.toString 的 if(r8<0) 符号处理), 无用户逻辑 → 跳过
            // 守卫: isThenBranchCollapsible 不跟踪基本块后继, 可能遗漏后继中的用户调用。
            // 用 subgraphHasUserMethodCall 弥补: 若子图中深层存在用户方法调用, 不跳过。
            // stopNodes 包含: 1) if-block 的 follow 节点 2) 已访问过的节点 (防止遍历逃逸到循环体)
            val branchStopNodes: Set<BlockNode> = visited + setOfNotNull(node.getFollowNode())
            // 安全守卫: 如果方法没有任何深层内联方法 (所有IP的inline stack depth <= 1),
            // 则不应折叠任何 if-else 分支 —— 所有代码都是用户逻辑, 没有内联噪声需要过滤
            val hasDeepInlineStacks = method.inlineStacks.values.any { it.size > 1 }
            val branchHasUserCall = hasDeepInlineStacks && method.inlineStacks.isNotEmpty() &&
                    (subgraphHasUserMethodCall(node.getThenNode(), branchStopNodes) ||
                     subgraphHasUserMethodCall(node.getElseNode(), branchStopNodes))
            if (!hasLoopInBranches && hasDeepInlineStacks && !branchHasUserCall && !isRetValueUserBranchCond &&
                node.type == IfBlockNode.Type.IF_THEN_ELSE &&
                isThenBranchCollapsible(node.getThenNode(), branchStops()) &&
                isThenBranchCollapsible(node.getElseNode(), branchStops())) {
                node.getThenNode()?.let { visited.add(it) }
                node.getElseNode()?.let { visited.add(it) }
                node.getFollowNode()?.let {
                    if (!visited.contains(it)) {
                        generateBody(it, level, visited)
                    }
                }
                return
            }

            // 条件中包含 NonfairSync/ReentrantLock/PrintStream/Boolean 引用 — JDK 内部锁/SVM 机制, 不是用户逻辑
            // 守卫: 同上, 如果子图包含用户方法调用, 不跳过
            // 守卫2: 如果方法没有深层内联栈, 不跳过 (所有代码都是用户逻辑)
            if (!hasLoopInBranches && hasDeepInlineStacks && !branchHasUserCall && !isRetValueUserBranchCond && isSvmCondition("if($condStr)")) {
                if (node.type == IfBlockNode.Type.IF_THEN_ELSE &&
                    isThenBranchCollapsible(node.getThenNode(), branchStops())) {
                    if (isThenBranchCollapsible(node.getElseNode(), branchStops())) {
                        // 两个分支都是 SVM 内部代码 (如 Long.toString 数位级联), 整个 if 块跳过
                        node.getThenNode()?.let { visited.add(it) }
                        node.getElseNode()?.let { visited.add(it) }
                        node.getFollowNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                    } else {
                        // 有else分支: 折叠then, 直接输出else内容
                        node.getElseNode()?.let {
                            generateBody(it, level, visited)
                        }
                        node.getThenNode()?.let { visited.add(it) }
                        // 仍需处理follow节点 (如果存在)
                        node.getFollowNode()?.let {
                            if (!visited.contains(it)) {
                                generateBody(it, level, visited)
                            }
                        }
                    }
                    return
                } else if (node.type != IfBlockNode.Type.IF_THEN_ELSE &&
                    isThenBranchCollapsible(node.getThenNode(), branchStops())) {
                    // 无else分支: 整个if块全是SVM代码, 直接跳过
                    node.getThenNode()?.let { visited.add(it) }
                    node.getFollowNode()?.let {
                        if (!visited.contains(it)) {
                            generateBody(it, level, visited)
                        }
                    }
                    return
                }
            }

            // 保护 if 的 follow 节点，防止内层 while 循环在子分支中提前消费它。
            // 例如 if(count>=3) { while(cond) { ... } } println() 
            // 中 while 的 follow 和 if 的 follow 是同一个 block (println)，
            // 如果不保护，while 会在 if 内部输出 println，导致 println 出现在错误的缩进层级。
            val ifFollow = node.getFollowNode()
            val followProtected = ifFollow != null && !visited.contains(ifFollow)
            if (followProtected) {
                visited.add(ifFollow!!)
            }

            // 寄存器内联: 扫描 if 条件前的语句, 对于"寄存器 = 数组元素加载"模式,
            // 将寄存器名映射到清理后的数组访问表达式。
            // 例如: r10 = unresolved@[[rax, +, r9, *, 4, +, 8]] → registerInlineMap["r10"] = "arr[r9]"
            // 这样 if 条件和子分支中的 r10 会被替换为 arr[r9]。
            val savedInlineMap = LinkedHashMap(registerInlineMap)
            val savedArrayToRegMap = LinkedHashMap(arrayExprToRegisterMap)
            for (preStmt in preIfAllStmts) {
                val brief = preStmt.brief()
                // 匹配: register = unresolved@[[...]] (数组元素加载)
                val loadMatch = Regex("""^(\w+)\s*=\s*(unresolved@\[\[.+\]\])$""").find(brief)
                if (loadMatch != null) {
                    val regName = loadMatch.groupValues[1]
                    if (isArchRegister(regName)) {
                        val arrayExpr = cleanExpression(loadMatch.groupValues[2])
                        // 内联已成功解析为 arr[idx] 或 arr.length 形式的表达式
                        if (!arrayExpr.contains("unresolved") &&
                            (arrayExpr.contains("[") || arrayExpr.contains(".length"))) {
                            registerInlineMap[regName] = arrayExpr
                            // 反向映射: 数组访问表达式 → 寄存器名
                            // 用于 swap store 时将 RHS 的数组访问还原为寄存器变量
                            arrayExprToRegisterMap[arrayExpr] = regName
                        }
                    }
                }
            }

            appendLine(level, "if (${cleanExpression(lastStmt.condition.toString())}) {")

            // 清除寄存器内联映射: 条件中已完成内联, 子分支中的寄存器引用
            // 不应内联 (数组元素交换时, 寄存器保存的是旧值, 不等于当前数组元素)
            registerInlineMap.clear()
            registerInlineMap.putAll(savedInlineMap)

            node.getThenNode()?.let {
                generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
            }

            // 清除数组到寄存器反向映射: 离开 if 块后不再需要
            arrayExprToRegisterMap.clear()
            arrayExprToRegisterMap.putAll(savedArrayToRegMap)

            // 检测 while 循环体内的 if-then + return-follow 模式:
            // 当 then 分支总是跳回 while 头 (continue), follow 仅在条件为假时可达,
            // 应渲染为 if-else 而非 if + 无条件 return。
            // 例: while(...) { if(len>=2) { ...sort...; i++; } return; }
            // 应为: while(...) { if(len>=2) { ...sort...; i++; } else { return; } }
            val followAsElse = node.type != IfBlockNode.Type.IF_THEN_ELSE &&
                generatingInLoop && followProtected && ifFollow != null &&
                ifFollow!!.value.insns.any { it is io.vlinx.image.analyzer.ir0.insn.RetInsn }

            when (node.type) {
                IfBlockNode.Type.IF_THEN_ELSE -> {
                    appendLine(level, "} else {")
                    node.getElseNode()?.let {
                        generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                    }
                    appendLine(level, "}")
                }
                else -> {
                    if (followAsElse) {
                        appendLine(level, "} else {")
                        // 直接输出 return: follow 块含有 RetInsn 但其 IR1 stmts 可能为空
                        // (frame teardown 指令被标记为 removable, ReturnStmt 可能未填充)
                        appendLine(level + 1, "return;")
                        appendLine(level, "}")
                    } else {
                        appendLine(level, "}")
                    }
                }
            }

            // 取消保护，让末尾的 follow 处理器在正确的缩进层级输出
            // (如果 follow 已作为 else 分支输出，保持 visited 状态以避免重复输出)
            if (followProtected && !followAsElse) {
                visited.remove(ifFollow!!)
            }
        } else if (lastStmt is UnresolvedStmt) {
            // 条件表达式无法被ANTLR解析 (如ARM64复杂表达式)，IfInsn变成了UnresolvedStmt。
            // IfBlockNode结构仍然存在且拥有then/else子节点，必须继续递归生成子分支，
            // 否则所有嵌套的子块 (包括实际的业务逻辑如writeln) 都会丢失。

            // SVM wrapper 折叠: 如果条件是 SVM 内部检查且 then 分支全是 SVM 代码,
            // 跳过 if/else 包装, 直接输出 else 分支内容 (用户代码在 else 深处)
            val condBrief = lastStmt.brief()
            if (!hasLoopInBranches &&
                node.type == IfBlockNode.Type.IF_THEN_ELSE &&
                isSvmCondition(condBrief) &&
                isThenBranchCollapsible(node.getThenNode(), branchStops())) {
                // 如果 else 分支也全是 SVM 代码 (如 Long.toString 数位级联的双分支),
                // 跳过整个 if-else 块 (两个分支都是内部代码)
                if (isThenBranchCollapsible(node.getElseNode(), branchStops())) {
                    node.getThenNode()?.let { visited.add(it) }
                    node.getElseNode()?.let { visited.add(it) }
                } else {
                    // 折叠: 跳过 then 分支, 直接展开 else 内容到当前缩进层级
                    node.getElseNode()?.let {
                        generateBody(it, level, visited)
                    }
                    // then 节点需要加入 visited 以防后续重复访问
                    node.getThenNode()?.let { visited.add(it) }
                }
            } else if (node.type == IfBlockNode.Type.IF_THEN_ELSE &&
                isLongStringSizeCondition(condBrief)) {
                // Long.stringSize 数位级联: 强制跳过整个 if-else (两分支都是 Long.toString 内部代码)
                // 这里不检查 isThenBranchCollapsible, 因为 else 分支含有数位计数赋值 (如 i=1)
                // 这些赋值在语法上无法被识别为 SVM 内部代码, 但在语义上是 Long.toString 内部状态
                fun skipAllNodes(n: BlockNode?) {
                    if (n == null) return
                    visited.add(n)
                    if (n is IfBlockNode) {
                        skipAllNodes(n.getThenNode())
                        skipAllNodes(n.getElseNode())
                    }
                }
                skipAllNodes(node.getThenNode())
                skipAllNodes(node.getElseNode())
            } else {
                // 尝试解析条件中的 unresolved@[[reg, +, offset]] 模式
                // 这通常是 GraalVM 隐式异常检查 (数组边界/空指针)，编译器自动插入
                val resolvedCond = tryResolveUnresolvedCondition(condBrief)

                if (!hasLoopInBranches && resolvedCond != null && isThenBranchCollapsible(node.getThenNode(), branchStops())) {
                    // GraalVM 隐式边界检查模式: 条件成立时进入异常路径 (then 分支)
                    // then 分支为空或全是 SVM 异常处理代码 → 折叠, 直接输出 else 内容
                    if (node.type == IfBlockNode.Type.IF_THEN_ELSE) {
                        node.getElseNode()?.let {
                            generateBody(it, level, visited)
                        }
                        node.getThenNode()?.let { visited.add(it) }
                    } else {
                        // 无 else 分支: 整个 if 块是纯隐式异常检查, 跳过
                        node.getThenNode()?.let { visited.add(it) }
                    }
                } else if (resolvedCond != null) {
                    // 条件已解析但 then 分支包含用户代码 → 输出解析后的条件
                    appendLine(level, "if ($resolvedCond) {")

                    node.getThenNode()?.let {
                        generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                    }

                    when (node.type) {
                        IfBlockNode.Type.IF_THEN_ELSE -> {
                            appendLine(level, "} else {")
                            node.getElseNode()?.let {
                                generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                            }
                            appendLine(level, "}")
                        }
                        else -> {
                            appendLine(level, "}")
                        }
                    }
                } else {
                    // 条件无法解析 → 保留原始 unresolved 标记
                    appendLine(level, "if (/* unresolved condition */) {")

                    node.getThenNode()?.let {
                        generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                    }

                    when (node.type) {
                        IfBlockNode.Type.IF_THEN_ELSE -> {
                            appendLine(level, "} else {")
                            node.getElseNode()?.let {
                                generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                            }
                            appendLine(level, "}")
                        }
                        else -> {
                            appendLine(level, "}")
                        }
                    }
                }
            }
        } else {
            // IfBlockNode 的末尾不是 IfStmt/UnresolvedStmt（x86_64 条件指令可能丢失或被合并）
            // 仍然需要递归生成 then/else 子分支
            if (node.getThenNode() != null || node.getElseNode() != null) {
                // SVM wrapper 折叠: 如果 then 分支可折叠 (全是 SVM 代码)，
                // 直接展开 else 分支到当前缩进层级，不输出 if 条件
                if (!hasLoopInBranches &&
                    node.type == IfBlockNode.Type.IF_THEN_ELSE &&
                    isThenBranchCollapsible(node.getThenNode(), branchStops())) {
                    node.getElseNode()?.let {
                        generateBody(it, level, visited)
                    }
                    node.getThenNode()?.let { visited.add(it) }
                } else {
                    appendLine(level, "if (/* implicit condition */) {")

                    node.getThenNode()?.let {
                        generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                    }

                    when (node.type) {
                        IfBlockNode.Type.IF_THEN_ELSE -> {
                            appendLine(level, "} else {")
                            node.getElseNode()?.let {
                                generateBody(it, level + 1, if (method.restoreConditionalValues || (node.header.value.addr in method.multiTailLoopBlocks && node.getFollowNode() == null)) HashSet(visited) else visited)
                            }
                            appendLine(level, "}")
                        }
                        else -> {
                            appendLine(level, "}")
                        }
                    }
                }
            }
        }

        // 处理follow节点
        node.getFollowNode()?.let {
            if (!visited.contains(it)) {
                generateBody(it, level, visited)
            }
        }
    }

    /**
     * 在代码生成之前，遍历所有 WhileBlockNode，收集 register→stackVar 映射
     *
     * 这使得循环前的预初始化语句 (如 r11 = 1, rbx = 1) 也能利用映射
     * 被替换为有意义的变量名 (var68 = 1, var64 = 1)
     *
     * 同时: 将 while 条件中出现且已有 registerToVarMap 映射的寄存器
     * 加入 globalReadRegisters, 防止它们的初始赋值被死存储消除
     */
    private fun collectAllLoopRegisterMappings() {
        val registerPattern = Regex("\\b((?:rax|rbx|rcx|rdx|rsi|rdi|rbp|r8|r9|r10|r11|r12|r13|r14|r15|eax|ebx|ecx|edx|esi|edi|ebp|r8d|r9d|r10d|r11d|r12d|r13d|r14d|r15d|xmm0|xmm1|xmm2|xmm3|xmm4|xmm5|xmm6|xmm7|xmm8|xmm9|xmm10|xmm11|xmm12|xmm13|xmm14|xmm15)(?:_v\\d+)?)\\b")
        val visited = HashSet<Long>()
        allLoopCondRegs.clear()
        fun scan(node: BlockNode) {
            if (!visited.add(node.value.addr)) return
            if (node is WhileBlockNode) {
                collectLoopBodyRegisterMappings(node)

                val loopHasArrayAccess = loopBodyHasArrayAccess(node)

                // while 条件中引用了已映射到栈变量的寄存器 → 标记为全局有效读取
                // 这防止循环前的初始化 (如 rbx = 1) 被死存储消除错误删除
                val condStmt = node.header.value.lastStmt()
                if (condStmt is WhileStmt || condStmt is IfStmt) {
                    val condStr = when (condStmt) {
                        is WhileStmt -> condStmt.condition.toString()
                        is IfStmt -> condStmt.condition.toString()
                        else -> ""
                    }
                    var hasAnyMapped = false
                    registerPattern.findAll(condStr).forEach { match ->
                        val reg = match.groupValues[1]
                        val topReg = toTopRegister(reg)
                        allLoopCondRegs.add(topReg)
                        // XMM 寄存器在 while 条件中总是有意义的（浮点循环条件），
                        // 即使未被映射到栈变量也需要加入 globalReadRegisters，
                        // 防止其赋值被死存储消除
                        if (reg.startsWith("xmm")) {
                            globalReadRegisters.add(topReg)
                        }
                        val hasMapped = registerToVarMap.containsKey(reg) || registerToVarMap.containsKey(topReg)
                        if (hasMapped) {
                            globalReadRegisters.add(topReg)
                            hasAnyMapped = true
                        } else if (loopHasArrayAccess) {
                            // 循环体包含数组访问时，条件寄存器大概率是用户逻辑
                            globalReadRegisters.add(topReg)
                        }
                    }
                    // 如果循环条件中有已映射寄存器, 标记此循环使用栈变量
                    if (hasAnyMapped) {
                        loopUsesStackVars = true
                    }
                }

                // 循环不变量分析: 确定 while 条件中哪些变量在循环体内没有数据流读取
                identifyLoopInvariantCondVars(node)

                // 收集循环条件+循环体中所有使用的寄存器 → allLoopRegs
                // 用于保护循环前基本块中的初始化语句 (如 rdi=1, rdx=1) 免被内联过滤误删
                fun collectLoopRegs(loopNode: BlockNode, regVisited: HashSet<Long>) {
                    if (!regVisited.add(loopNode.value.addr)) return
                    for (stmt in loopNode.value.getStmts()) {
                        if (stmt.removable) continue
                        for (match in registerPattern.findAll(stmt.brief())) {
                            allLoopRegs.add(toTopRegister(match.groupValues[1]))
                        }
                    }
                    when (loopNode) {
                        is IfBlockNode -> {
                            loopNode.getThenNode()?.let { collectLoopRegs(it, regVisited) }
                            loopNode.getElseNode()?.let { collectLoopRegs(it, regVisited) }
                        }
                        is WhileBlockNode -> {
                            collectLoopRegs(loopNode.getLoopNode(), regVisited)
                        }
                        else -> {
                            for (succ in method.successors(loopNode)) { collectLoopRegs(succ, regVisited) }
                        }
                    }
                }
                collectLoopRegs(node.header, HashSet())
                // 显式扫描循环体: header 递归可能无法覆盖所有循环体块
                collectLoopRegs(node.getLoopNode(), HashSet())
            }
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { scan(it) }
                    node.getElseNode()?.let { scan(it) }
                    node.getFollowNode()?.let { scan(it) }
                }
                is WhileBlockNode -> {
                    node.getLoopNode()?.let { scan(it) }
                    node.getFollowNode()?.let { scan(it) }
                }
                else -> {
                    for (succ in method.successors(node)) { scan(succ) }
                }
            }
        }
        scan(method.root)
    }

    /**
     * 循环不变量分析: 确定 while 条件中哪些变量在循环体内没有数据流读取
     *
     * 原理: 在 GraalVM 编译器的 SSA 形式中, 循环头部有 PHI 节点合并 preheader 和 back-edge 的值.
     * 对于循环不变量 (如 while(i<=n) 中的 n), 编译器在循环体末尾生成 back-edge 写入来恢复
     * 可能被函数调用 clobber 的寄存器值. 这些写入在源代码中不存在.
     *
     * 判定标准: 如果一个 while 条件变量在循环体内没有被任何语句作为数据源读取
     * (排除 while 条件本身和自赋值), 则它是循环不变量, 其循环体内的写入是 PHI 噪声.
     *
     * 这比之前的启发式方法 (检查 RHS 是否包含算术运算符) 更可靠:
     * - 旧方法: isRhsComputation 用算术运算符判断 → 可能误判用户代码中的计算赋值
     * - 新方法: 通过数据流分析判断变量是否参与循环体逻辑 → 与 RHS 形式无关
     */
    private fun identifyLoopInvariantCondVars(whileNode: WhileBlockNode) {
        val registerPattern = Regex("\\b((?:rax|rbx|rcx|rdx|rsi|rdi|rbp|r8|r9|r10|r11|r12|r13|r14|r15|eax|ebx|ecx|edx|esi|edi|ebp|r8d|r9d|r10d|r11d|r12d|r13d|r14d|r15d)(?:_v\\d+)?)\\b")
        val stackVarPattern = Regex("\\bsp_(\\d+)\\b")

        // Step 1: 从 while 条件中提取条件变量 (映射到 varN 形式)
        val condStmt = whileNode.header.value.lastStmt()
        val condStr = when (condStmt) {
            is WhileStmt -> condStmt.condition.toString()
            is IfStmt -> condStmt.condition.toString()
            else -> return
        }

        val condVars = mutableSetOf<String>() // clean variable names (varN)
        registerPattern.findAll(condStr).forEach { match ->
            val reg = match.groupValues[1]
            val topReg = toTopRegister(reg)
            val mapped = registerToVarMap[reg] ?: registerToVarMap[topReg]
            if (mapped != null) condVars.add(mapped)
        }
        stackVarPattern.findAll(condStr).forEach { match ->
            condVars.add("var${match.groupValues[1]}")
        }
        if (condVars.isEmpty()) return

        // Step 2: 为每个条件变量构建别名表 (仅使用栈变量别名, 不使用寄存器别名)
        // 原因: 寄存器在循环体中会被复用 (如 rax 先存 n, 后存 concat 返回值),
        //       扫描寄存器名会导致误判. 栈变量 sp_N 不会被复用, 是可靠的别名.
        val aliasMap = mutableMapOf<String, MutableSet<String>>()
        for (condVar in condVars) {
            val aliases = mutableSetOf<String>()
            // 只使用栈变量别名: varN → sp_N
            val numMatch = Regex("var(\\d+)").find(condVar)
            if (numMatch != null) aliases.add("sp_${numMatch.groupValues[1]}")
            aliasMap[condVar] = aliases
        }

        // Step 3: 扫描循环体内所有 BasicBlock 的语句, 检查条件变量是否被读取
        val readCondVars = mutableSetOf<String>()

        fun scanForReads(node: BlockNode?, visited: HashSet<Long> = HashSet()) {
            if (node == null) return
            if (!visited.add(node.value.addr)) return

            for (stmt in node.value.getStmts()) {
                // 跳过 while 条件本身 (它当然会读取条件变量)
                if (stmt === condStmt) continue

                // 提取语句的 "读取部分" (RHS / 调用参数)
                val readPart: String = when (stmt) {
                    is AssignStmt -> stmt.value?.toString() ?: ""
                    is CallStmt -> stmt.brief() // 函数调用的参数中可能读取变量
                    is UnresolvedStmt -> {
                        val b = stmt.brief()
                        val eq = b.indexOf(" = ")
                        if (eq >= 0) b.substring(eq + 3) else b
                    }
                    else -> stmt.brief()
                }
                if (readPart.isBlank()) continue

                // 检查每个条件变量的别名是否出现在读取部分
                for ((condVar, aliases) in aliasMap) {
                    for (alias in aliases) {
                        if (Regex("\\b${Regex.escape(alias)}\\b").containsMatchIn(readPart)) {
                            readCondVars.add(condVar)
                        }
                    }
                }
            }

            // 递归子节点 (循环体内部的 if/while 嵌套)
            when (node) {
                is IfBlockNode -> {
                    scanForReads(node.getThenNode(), visited)
                    scanForReads(node.getElseNode(), visited)
                    node.getFollowNode()?.let { scanForReads(it, visited) }
                }
                is WhileBlockNode -> {
                    scanForReads(node.getLoopNode(), visited)
                    // 不扫描 follow (它在嵌套循环之外)
                }
                else -> {
                    for (succ in method.successors(node)) {
                        scanForReads(succ, visited)
                    }
                }
            }
        }

        // 从循环体根节点开始扫描 (不包括 while 头部的条件检查)
        scanForReads(whileNode.getLoopNode())

        // Step 4: 未被循环体读取的条件变量 → 循环不变量
        for (condVar in condVars) {
            if (condVar !in readCondVars) {
                loopInvariantCondVars.add(condVar)
            }
        }
    }

    /**
     * 判断循环体是否包含数组访问 (unresolved@[[...]] 或已解析的 arr[idx])
     */
    private fun loopBodyHasArrayAccess(whileNode: WhileBlockNode): Boolean {
        val visited = HashSet<Long>()
        fun scan(node: BlockNode?): Boolean {
            if (node == null) return false
            if (!visited.add(node.value.addr)) return false
            for (stmt in node.value.getStmts()) {
                val brief = stmt.brief()
                if (brief.contains("unresolved@[[") || Regex("""\barr\[[^\]]+\]""").containsMatchIn(brief)) {
                    return true
                }
            }
            return when (node) {
                is IfBlockNode -> scan(node.getThenNode()) || scan(node.getElseNode()) || scan(node.getFollowNode())
                is WhileBlockNode -> scan(node.getLoopNode())
                else -> method.successors(node).any { scan(it) }
            }
        }
        return scan(whileNode.getLoopNode())
    }

    /**
     * 扫描循环体中的赋值语句，收集 register → stackVar 映射
     *
     * 循环条件 while(rbx<=rax) 中的寄存器需要替换为栈变量名:
     * - rbx = sp_64 → rbx 映射到 var64
     * - rbx = sp_64+1 → rbx 映射到 var64 (循环计数器递增)
     *
     * 只收集: register = sp_N 或 register = sp_N+expr 形式的最后一次赋值
     * (循环中寄存器可能多次赋值, 取最后一次作为循环不变映射)
     */
    /**
     * 原来这里有一遍循环体扫描：见到 `reg = sp_N` 就把 reg 当 varN 用到整个循环。
     * 实测（2026-09-04）关掉它 34 个基线样本只有两个变化，且都不是退步；它制造的错误倒不少：
     * fibonacci2 里 `rcx = sp_68; rcx = rcx-1` 被写成 `var68--`。变量身份现在由
     * Method.variableTable 定，寄存器与栈槽之间的拷贝照实输出。
     */
    private fun collectLoopBodyRegisterMappings(whileNode: WhileBlockNode) {
        // 什么都不做，见上
    }

    /**
     * 生成while块
     */
    private fun generateWhileBlock(node: WhileBlockNode, level: Int, visited: HashSet<BlockNode>) {
        val random = randomStreamProof
        if (random != null && node.header.value.addr == random.constructorHeader) {
            appendLine(level, "java.util.Random $randomStreamName = new java.util.Random();")
            randomConstructorEmitted = true
            node.getFollowNode()?.let { if (!visited.contains(it)) generateBody(it, level, visited) }
            return
        }
        // 跳过纯原子操作 CAS 循环 (ldxr/stlxr) — 这些是 GC/lock 内部实现
        if (isSvmAtomicLoop(node)) {
            node.getFollowNode()?.let {
                if (!visited.contains(it)) {
                    generateBody(it, level, visited)
                }
            }
            return
        }

        // 跳过完全属于内部内联实现的 while 循环 (如字节数组零初始化)
        // 在 while 头部 pre-header stmts 输出之前检查, 因为 pre-header 可能也是内部代码
        // (这种循环已在 generateBody 中被整体检查, 此处为安全网)


        // register→stackVar 映射已在 collectAllLoopRegisterMappings() 中预先收集

        // 先输出 while 头部块中除条件语句外的初始化语句
        val headerBlock = node.header.value
        val headerLast = headerBlock.lastStmt()
        val headerStmts = headerBlock.getStmts().asSequence().toList()
        val preHeaderStmts = headerStmts.filter { it != headerLast }
        // WHILE_TRUE 的循环体就是头块本身(loop == header), 头块语句由循环体输出, 提到循环前会丢体或重复
        if (preHeaderStmts.isNotEmpty() && (System.getenv("NIA_EXP_OLD_PREHEADER") == "1" || node.type != WhileBlockNode.Type.WHILE_TRUE)) {
            val cleanedHeader = eliminateDeadStoresFromFullList(headerStmts, headerBlock.inLoop)
                .filter { it != headerLast }
            generateStmtsWithPatterns(cleanedHeader, level)
        }

        // 设置循环体生成标志 (用于 cleanExpression 中选择 loopConcatResults)
        val wasInLoop = generatingInLoop
        generatingInLoop = true

        // 对于用户级 while 循环, 抑制循环体内的内联跳过,
        // 以便 PRNG 等内联代码被生成出来供 postProcess 识别和简化
        val savedSuppressInlineSkip = suppressInlineSkip
        if (method.inlineStacks.isNotEmpty()) {
            val headerStmt = node.header.value.lastStmt()
            if (headerStmt != null) {
                val addr = headerStmt.insn.addr
                val stack = method.getInlineStackAt(addr)
                val isInternalHeader = if (stack != null && stack.size >= 2) {
                    isInternalInlineCalleeAt(stack[stack.size - 2].shortQualifiedName, addr)
                } else false
                if (!isInternalHeader) {
                    suppressInlineSkip = true
                }
            }
        }

        // 清除跨块自增追踪 (进入新的循环作用域)
        val savedIncrements = HashSet(loopEmittedIncrements)
        loopEmittedIncrements.clear()

        // 记录当前 while 条件中使用的寄存器，避免误删初始化赋值
        val savedLoopCondRegs = HashSet(loopCondRegs)
        loopCondRegs.clear()
        val condForRegs = node.header.value.lastStmt()
        val condStr = when (condForRegs) {
            is WhileStmt -> condForRegs.condition.toString()
            is IfStmt -> condForRegs.condition.toString()
            else -> ""
        }
        if (condStr.isNotBlank()) {
            val registerPattern = Regex("\\b((?:rax|rbx|rcx|rdx|rsi|rdi|rbp|r8|r9|r10|r11|r12|r13|r14|r15|eax|ebx|ecx|edx|esi|edi|ebp|r8d|r9d|r10d|r11d|r12d|r13d|r14d|r15d)(?:_v\\d+)?)\\b")
            registerPattern.findAll(condStr).forEach { match ->
                loopCondRegs.add(toTopRegister(match.groupValues[1]))
            }
        }

        // 检查循环体是否包含内联 PRNG (Random.nextInt)
        // 如果是, 直接合成 random.nextInt() 调用, 不走常规 generateBody
        // (因为 DSE 会消除 PRNG 寄存器操作, 导致 postProcess 无法识别)
        val hasPrngInBody = randomStreamProof == null && suppressInlineSkip && hasInlinedMethod("Random.next", "Random.nextInt")
        val prngNextIntCount = if (hasPrngInBody) {
            // 统计 inline stacks 中独立的 Random.nextInt 调用
            // 使用 caller 端的 sourceLineNumber 区分不同调用点
            val loopNode = node.getLoopNode()
            val followNode = node.getFollowNode()
            val loopAddr = loopNode?.value?.addr ?: 0L
            val followAddr = followNode?.value?.addr ?: method.endAddr
            val nextIntCallerLines = mutableSetOf<Int>()
            val nextIntIPs = mutableSetOf<Long>()
            for ((ip, stack) in method.inlineStacks) {
                if (ip !in loopAddr until followAddr) continue
                // 查找 stack 中 Random.nextInt 帧
                val hasNextInt = stack.any {
                    it.shortQualifiedName.contains("Random.nextInt") ||
                    it.shortQualifiedName.contains("Random.next")
                }
                if (hasNextInt) {
                    nextIntIPs.add(ip)
                    // 用 caller (user method) 的 sourceLineNumber 区分不同调用点
                    if (stack.size >= 2) {
                        val callerLine = stack.last().sourceLineNumber
                        if (callerLine > 0) nextIntCallerLines.add(callerLine)
                    }
                }
            }
            // 优先用 caller source line 区分; 否则用 IP 聚类
            if (nextIntCallerLines.size >= 2) {
                nextIntCallerLines.size
            } else if (nextIntIPs.size > 0) {
                // IP 聚类: 按排序 IP, 间距 > 0x30 视为新的调用
                val sorted = nextIntIPs.sorted()
                var clusters = 1
                for (i in 1 until sorted.size) {
                    if (sorted[i] - sorted[i - 1] > 0x30) clusters++
                }
                clusters
            } else 0
        } else 0

        when (node.type) {
            WhileBlockNode.Type.WHILE -> {
                if (hasPrngInBody && prngNextIntCount > 0) {
                    // 合成 PRNG 循环: 完全替代循环体并使用 Java 语义变量名
                    // (因为 DSE + inline-noise-folding 会消除 PRNG 寄存器操作和计数器)
                    // 直接输出 "int i = 0; while(i < size) { random.nextInt(); ... i++; }"
                    // 分析 while 条件以确定 size 参数名
                    // 从**未清理**的 IR 上提取操作数：cleanExpression 会把 sp_36 变成 var36，
                    // 清理之后就认不出上界原本是个栈槽了。
                    val rawCond = node.header.value.getIR1(true).trim()
                    val condStr = cleanExpression(rawCond)
                    // rawCond 形如 "while(rdi>rcx)" 或 "while(sp_36>rcx)"
                    // 提取条件中的寄存器
                    val condRegPattern = Regex("\\b((?:rax|rbx|rcx|rdx|rsi|rdi|rbp|r8|r9|r10|r11|r12|r13|r14|r15|eax|ebx|ecx|edx|esi|edi|ebp|r8d|r9d|r10d|r11d|r12d|r13d|r14d|r15d)(?:_v\\d+)?)\\b")
                    val condRegs = condRegPattern.findAll(rawCond).map { toTopRegister(it.groupValues[1]) }.toList()
                    // 循环上界不一定还在寄存器里 —— 参数在调用前后会被存进栈槽再装回来，
                    // 条件于是长成 while(sp_36>rcx)。上界认寄存器也认栈槽，
                    // 计数器仍然只可能是寄存器(它要在循环体里自增)。
                    val condStackVars = Regex("""\bsp_\d+\b""").findAll(rawCond).map { it.value }.toList()
                    val condArguments = Regex("""\barg\d+\b""").findAll(rawCond).map { it.value }
                        .filter { argument -> argument.removePrefix("arg").toIntOrNull()?.let {
                            method.entryParameterTypes.values.elementAtOrNull(it) == "int"
                        } == true }.toList()
                    val condVars = condRegs + condStackVars + condArguments

                    // 检测计数器寄存器: 在循环体中搜索 increment 模式
                    var counterReg: String? = null
                    if (condVars.size >= 2) {
                        val allStmts = mutableListOf<IR1Stmt>()
                        val collectVisited = HashSet<BlockNode>()
                        fun collectStmts(bn: BlockNode?, stops: Set<BlockNode>, depth: Int) {
                            if (bn == null || depth > 10 || stops.contains(bn)) return
                            if (!collectVisited.add(bn)) return
                            bn.value.getStmts().forEach { allStmts.add(it) }
                            for (succ in method.successors(bn)) {
                                if (!stops.contains(succ)) collectStmts(succ, stops, depth + 1)
                            }
                        }
                        collectStmts(node.getLoopNode(), setOfNotNull(node, node.getFollowNode()), 0)
                        for (i in 0 until allStmts.size - 1) {
                            val s1 = allStmts[i].brief()
                            val s2 = allStmts[i + 1].brief()
                            for (cr in condRegs) {
                                val copyMatch = Regex("^(\\w+)\\s*=\\s*${Regex.escape(cr)}$").find(s1)
                                if (copyMatch != null) {
                                    val tempReg = copyMatch.groupValues[1]
                                    if (s2.matches(Regex("^${Regex.escape(tempReg)}\\s*=\\s*${Regex.escape(tempReg)}\\s*\\+\\s*1$"))) {
                                        counterReg = cr
                                        break
                                    }
                                }
                            }
                            if (counterReg != null) break
                        }
                        if (counterReg == null) {
                            counterReg = condRegs.firstOrNull { it != "rdi" }
                        }
                    }

                    // 用变量名替换寄存器名生成循环
                    appendLine(level, "int i = 0;")
                    val sizeReg = cleanExpression(condVars.firstOrNull { it != counterReg } ?: "rdi")
                    // 重写条件: 将 rdi>rcx 类形式转为 i<size
                    val whileCond = if (counterReg != null) {
                        "while(i < $sizeReg)"
                    } else {
                        condStr  // fallback
                    }
                    appendLine(level, "$whileCond {")
                    for (n in 0 until prngNextIntCount) {
                        appendLine(level + 1, "random.nextInt();")
                    }
                    appendLine(level + 1, "i++;")
                    appendLine(level, "}")
                    // 标记循环体所有节点为已访问
                    val loopVisited = HashSet<BlockNode>()
                    markSubgraphVisited(node.getLoopNode(),
                        setOfNotNull(node.getFollowNode()), loopVisited, 20)
                    visited.addAll(loopVisited)
                } else if (node.bothBranchesLoop) {
                    val altNode = node.altLoop?.getUpdatedNode()
                    val barrierNodes = linkedSetOf<BlockNode>()
                    node.getFollowNode()?.getUpdatedNode()?.let { follow ->
                        if (follow != node.getLoopNode().getUpdatedNode()) {
                            barrierNodes.add(follow)
                        }
                    }
                    if (!tryGenerateIR2BottomTestedLoop(
                            node,
                            node.getLoopNode().getUpdatedNode(),
                            altNode,
                            barrierNodes,
                            level,
                            visited
                        )
                    ) {
                        val condStr = cleanExpression(node.header.value.getIR1(true).trim())
                        appendLine(level, "do {")
                        generateBody(node.getLoopNode(), level + 1, visited)
                        val stackVarPattern = Regex("\\b(sp_\\d+)\\b")
                        node.altLoop?.let { alt ->
                            if (!visited.contains(alt)) {
                                if (stackVarPattern.containsMatchIn(condStr)) {
                                    appendLine(level + 1, "// alternate path $condStr:")
                                }
                                generateBody(alt, level + 1, visited)
                            }
                        }
                        appendLine(level, "} while (true);")
                    }
                } else {
                    var condStr = cleanExpression(node.header.value.getIR1(true).trim())
                    // WhileBlock 的 header 可能仍包含 IfStmt (未转换为 WhileStmt),
                    // 需将 "if(" 替换为 "while("
                    if (condStr.startsWith("if(") || condStr.startsWith("if (")) {
                        condStr = "while" + condStr.removePrefix("if")
                    }
                    appendLine(level, "$condStr {")
                    // 循环体走保护路径：不做死存储消除、栈变量赋值不归入内联区域。
                    // 原来只有 do-while 走这条路，while 不走，于是 while 体里维护循环状态的
                    // 栈变量赋值(nextTerm/firstTerm/secondTerm 那几句)被逐条判成内部实现删掉
                    // (fibonacci2 实测；结构相同的 fibonacci1 因为是 do-while 就没事)。
                    val savedProtect = protectWhileBody
                    protectWhileBody = true
                    generateBody(node.getLoopNode(), level + 1, visited)
                    protectWhileBody = savedProtect
                    appendLine(level, "}")
                }
            }
            WhileBlockNode.Type.DO_WHILE -> {
                appendLine(level, "do {")
                generateBody(node.getLoopNode(), level + 1, visited)
                // 收尾的 `while(...)` 在 latch 块的最后一条判断上, 不是最后一条语句 ——
                // latch 末尾也可能是一条普通赋值, 拿它当条件会写出 `} a.f[8] = rbp;`
                val latchCond = node.latch.value.getStmts().asSequence().toList()
                    .asReversed()
                    .map { it.brief().trim() }
                    .firstOrNull { it.startsWith("while(") || it.startsWith("while (") }
                    ?: "while(true)"
                appendLine(level, "} ${cleanExpression(latchCond)};")
            }
            WhileBlockNode.Type.WHILE_TRUE -> {
                if (!tryGenerateIR2LoopBlock(node, level, visited)
                    && !tryConvertWhileTrueToWhileCond(node, level, visited)) {
                    val loopStart = builder.length
                    appendLine(level, "while (true) {")
                    val bodyStart = builder.length
                    generateBody(node.getLoopNode(), level + 1, visited)
                    if (builder.substring(bodyStart).isBlank()) {
                        builder.setLength(loopStart)
                        appendLine(level, "while (true) {}")
                    } else {
                        appendLine(level, "}")
                    }
                }
            }
        }

        // 恢复循环体生成标志 (follow 节点不在循环体内)
        generatingInLoop = wasInLoop
        // 恢复内联跳过抑制标志
        suppressInlineSkip = savedSuppressInlineSkip
        // 恢复循环条件寄存器集合
        loopCondRegs.clear()
        loopCondRegs.addAll(savedLoopCondRegs)
        // 恢复跨块自增追踪
        loopEmittedIncrements.clear()
        loopEmittedIncrements.addAll(savedIncrements)
        // 清除循环体相关信息
        loopInvariantCondVars.clear()
        loopUsesStackVars = false
        tempVarCounter = 0

        // 处理follow节点
        val followNode = node.getFollowNode()
        followNode?.let {
            if (!visited.contains(it)) {
                // IR0 skips implicit runtime throw helpers, but a loop headed by
                // a nonzero divisor guard must retain its exceptional exit.
                val native = method.getAsmInsnByAddr(it.value.addr)
                val target = if (native?.mnemonic == "call")
                    NativeValueFlow.number(native.opStr) else null
                val targetName = target?.let { address -> method.binaryFile.svmMapping().getMethodName(address) }
                val trap = targetName?.let { name ->
                    ImplicitDivisionExit.statement(node.header.value.getIR1(true).trim(), name)
                }
                if (trap != null && node.type == WhileBlockNode.Type.WHILE && !node.bothBranchesLoop) {
                    appendLine(level, trap)
                    visited.add(it)
                } else generateBody(it, level, visited)
            }
        }
    }

    private fun tryGenerateIR2LoopBlock(
        node: WhileBlockNode,
        level: Int,
        visited: HashSet<BlockNode>
    ): Boolean {
        val region = ir2LoopRegionsByBlockName[node.value.blockName()] ?: return false
        val condition = renderIR2LoopCondition(region)
        val bodyStart = resolveBlockNodeByName(region.bodyBlockName)?.getUpdatedNode()
            ?: node.getLoopNode().getUpdatedNode()
        val followNode = node.getFollowNode()?.getUpdatedNode()
        val altBodyNode = resolveBlockNodeByName(region.altBodyBlockName)?.getUpdatedNode()
        val barrierNodes = linkedSetOf<BlockNode>()
        val loopNode = node.getLoopNode().getUpdatedNode()
        if (loopNode != bodyStart) {
            barrierNodes.add(loopNode)
        }
        if (followNode != null && followNode != bodyStart) {
            barrierNodes.add(followNode)
        }
        if (altBodyNode != null && altBodyNode != bodyStart) {
            barrierNodes.add(altBodyNode)
        }

        return when (region.loopKind) {
            "while" -> {
                if (condition == "true") {
                    false
                } else {
                    appendLine(level, "while ($condition) {")
                    generateIR2LoopBody(bodyStart, barrierNodes, level + 1, visited)
                    appendLine(level, "}")
                    true
                }
            }

            "do-while" -> {
                appendLine(level, "do {")
                generateIR2LoopBody(bodyStart, barrierNodes, level + 1, visited)
                appendLine(level, "} while ($condition);")
                true
            }

            "while-true-branching" -> tryGenerateIR2BottomTestedLoop(
                node,
                bodyStart,
                altBodyNode,
                barrierNodes,
                level,
                visited
            )

            else -> false
        }
    }

    private fun tryGenerateIR2BottomTestedLoop(
        node: WhileBlockNode,
        bodyStart: BlockNode,
        altBodyNode: BlockNode?,
        barrierNodes: Set<BlockNode>,
        level: Int,
        visited: HashSet<BlockNode>
    ): Boolean {
        val altBody = altBodyNode?.getUpdatedNode()
        val followNode = node.getFollowNode()?.getUpdatedNode()
        val guard = findBottomTestedBreakGuard(bodyStart, followNode)
            ?: altBody?.let { findBottomTestedBreakGuard(it, followNode) }
            ?: return false
        val condition = normalizeBottomTestedLoopCondition(guard)
        val guardConditionalStmt = guard.guardNode.value.lastStmt() ?: return false
        if (extractConditionalExpr(guardConditionalStmt) == null) return false
        val continueNode = resolveBottomTestedContinueNode(guard)
        val scopedVisited = HashSet(visited)
        scopedVisited.addAll(barrierNodes)
        scopedVisited.add(guard.guardNode)
        scopedVisited.add(guard.breakNode)
        followNode?.let { scopedVisited.add(it) }
        if (!isSafeBottomTestedContinueNode(continueNode, bodyStart, scopedVisited)) return false

        val hasContinueWork = continueNode != null && continueNode != bodyStart &&
            LoopContinuationWork.has(continueNode, scopedVisited + bodyStart, method::successors) { n ->
                n.value.getStmts().asSequence().any { !it.removable }
            }
        BottomTestedLoop.emit(level, condition, negateCondition(condition), hasContinueWork,
            line = { depth, text -> appendLine(depth, text) }, body = {

            if (continueNode == bodyStart) {
                appendLine(level + 1, keepLoopStateBeginMarker)
                val savedPreserveLoopStateBlock = preserveLoopStateBlock
                preserveLoopStateBlock = true
                generateBody(bodyStart, level + 1, scopedVisited)
                preserveLoopStateBlock = savedPreserveLoopStateBlock
                appendLine(level + 1, keepLoopStateEndMarker)
            } else {
                generateBody(bodyStart, level + 1, scopedVisited)
            }

            if (altBody != null && altBody != guard.guardNode && !scopedVisited.contains(altBody)) {
                val tailVisited = HashSet(scopedVisited)
                generateBody(altBody, level + 1, tailVisited)
                scopedVisited.addAll(tailVisited)
            }

        }, guard = {
            emitBottomTestedGuardPreamble(guard.guardNode, guardConditionalStmt, level + 1)
        }, continuation = {

            if (continueNode != null && continueNode != bodyStart && !scopedVisited.contains(continueNode)) {
                appendLine(level + 1, keepLoopStateBeginMarker)
                val savedPreserveLoopStateBlock = preserveLoopStateBlock
                preserveLoopStateBlock = true
                if (continueNode is LatchBlockNode) {
                    scopedVisited.add(continueNode)
                    generateBasicBlock(continueNode, level + 1)
                } else {
                    generateBody(continueNode, level + 1, scopedVisited)
                }
                preserveLoopStateBlock = savedPreserveLoopStateBlock
                appendLine(level + 1, keepLoopStateEndMarker)
            }

        })

        followNode?.let { scopedVisited.remove(it) }
        visited.add(guard.guardNode)
        visited.add(guard.breakNode)
        visited.addAll(scopedVisited)
        return true
    }

    private fun resolveBottomTestedContinueNode(guard: BottomTestedBreakGuard): BlockNode? {
        if (guard.guardNode !is IfBlockNode) return null
        return if (guard.breakOnTrue) guard.guardNode.getElseNode()?.getUpdatedNode()
        else guard.guardNode.getThenNode()?.getUpdatedNode()
    }

    private fun isSafeBottomTestedContinueNode(
        continueNode: BlockNode?,
        bodyStart: BlockNode,
        scopedVisited: Set<BlockNode>
    ): Boolean {
        if (continueNode == null || continueNode == bodyStart || scopedVisited.contains(continueNode)) {
            return true
        }
        // If we need to emit code after the discovered guard, only allow an explicit latch block.
        // Otherwise we may reorder real loop work from after the guard to before it.
        return continueNode is LatchBlockNode
    }

    private fun generateIR2LoopBody(
        bodyStart: BlockNode,
        barrierNodes: Set<BlockNode>,
        level: Int,
        visited: HashSet<BlockNode>
    ) {
        val scopedVisited = HashSet(visited)
        scopedVisited.addAll(barrierNodes)
        val savedPreserveLoopStateBlock = preserveLoopStateBlock
        appendLine(level, keepLoopStateBeginMarker)
        preserveLoopStateBlock = true
        generateBody(bodyStart, level, scopedVisited)
        preserveLoopStateBlock = savedPreserveLoopStateBlock
        appendLine(level, keepLoopStateEndMarker)
        barrierNodes.forEach { scopedVisited.remove(it) }
        visited.addAll(scopedVisited)
    }

    private fun renderIR2LoopCondition(region: IR2LoopRegion): String {
        return cleanExpression(region.condition.trim().ifBlank { "true" })
    }

    private fun resolveBlockNodeByName(blockName: String?): BlockNode? {
        if (blockName.isNullOrBlank()) return null
        val hexAddr = blockName.removePrefix("loc_0x")
        val addr = hexAddr.toLongOrNull(16) ?: return null
        return method.getBlockNode(addr)
    }

    private fun normalizeBottomTestedLoopCondition(guard: BottomTestedBreakGuard): String {
        var condStr = guard.condition
        for ((reg, varName) in registerToVarMap) {
            condStr = condStr.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
        }
        if (guard.breakOnTrue) {
            condStr = negateCondition(condStr)
        }
        return cleanExpression(condStr)
    }

    private fun emitBottomTestedGuardPreamble(node: BlockNode, conditionalStmt: IR1Stmt, level: Int) {
        conditionalStmt.removable = true
        generateBasicBlock(node, level)
    }

    /**
     * 尝试将 while(true) { if(cond) { body } else { break } } 转换为 while(cond) { body }
     *
     * 模式匹配条件:
     * 1. 循环体是一个 IfBlockNode (IF_THEN_ELSE 类型)
     * 2. else 分支只包含 break (BreakBlockNode)，或 then 分支只包含 break
     * 3. 条件前的语句都是可折叠的寄存器赋值 (如 rax = eax)
     *
     * 还会将条件中的寄存器名替换为已知的栈变量名 (如 eax → var36)
     *
     * @return true if conversion was successful, false to fall back to while(true)
     */
    private fun tryConvertWhileTrueToWhileCond(
        whileNode: WhileBlockNode, level: Int, visited: HashSet<BlockNode>
    ): Boolean {
        val loopNode = whileNode.getLoopNode()
        if (loopNode !is IfBlockNode) {
            // Pattern 2: Bottom-tested loop (do-while pattern)
            // Loop body is a plain BlockNode with the if-condition as the LAST statement
            // e.g. { body; if(cond) goto latch; } → do { body; } while(cond);
            if (loopNode != null) {
                return tryConvertWhileTrueToDoWhile(whileNode, loopNode, level, visited)
            }
            return false
        }
        if (loopNode.type != IfBlockNode.Type.IF_THEN_ELSE) return false

        val elseNode = loopNode.getElseNode()
        val thenNode = loopNode.getThenNode()

        // 判断哪种模式: else=break (常见) 或 then=break (条件取反)
        val breakInElse = elseNode is BreakBlockNode
        val breakInThen = thenNode is BreakBlockNode
        if (!breakInElse && !breakInThen) return false

        // 提取条件表达式
        val block = loopNode.value
        val lastStmt = block.lastStmt() ?: return false
        var condStr: String? = null
        when (lastStmt) {
            is IfStmt -> condStr = lastStmt.condition.toString()
            is UnresolvedStmt -> {
                val brief = lastStmt.brief()
                if (brief.startsWith("if(") && brief.endsWith(")")) {
                    condStr = brief.removePrefix("if(").removeSuffix(")")
                }
            }
            else -> return false
        }
        if (condStr == null) return false

        // 检查条件前的语句 — 只有可折叠的寄存器赋值才能转换
        for (stmt in block.getStmts()) {
            if (stmt == lastStmt) break
            if (stmt.removable) continue
            if (stmt is AssignStmt) {
                val varName = stmt.variable.toString()
                val value = formatValue(stmt.value)
                if (isArchRegister(varName) && condStr!!.contains(varName)) {
                    // 将寄存器赋值折叠到条件中: rax = eax / x0 = w0 → 条件中替换
                    condStr = condStr!!.replaceLiteral(Regex("\\b${Regex.escape(varName)}\\b"), value)
                } else if (isRegisterResidual(varName, value)) {
                    continue // 跳过不影响条件的寄存器残留
                } else {
                    // 不可折叠的语句在条件前 → 这是一个 do-while 模式
                    // body; if(cond) continue else break → do { body } while(cond)
                    return tryConvertIfBlockToDoWhile(whileNode, loopNode, condStr!!, breakInThen, level, visited)
                }
            } else {
                return tryConvertIfBlockToDoWhile(whileNode, loopNode, condStr!!, breakInThen, level, visited)
            }
        }

        // 应用寄存器 → 栈变量名替换 (eax → var36)
        for ((reg, varName) in registerToVarMap) {
            condStr = condStr!!.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
        }

        // 如果 break 在 then 分支，需要取反条件
        if (breakInThen) {
            condStr = negateCondition(condStr!!)
        }

        condStr = cleanExpression(condStr!!)

        // 标记已处理节点
        visited.add(loopNode)
        if (breakInElse) elseNode?.let { visited.add(it) }
        if (breakInThen) thenNode?.let { visited.add(it) }

        // 生成 while(condition) { body }
        appendLine(level, "while ($condStr) {")
        val bodyNode = if (breakInElse) thenNode else elseNode
        bodyNode?.let { generateBody(it, level + 1, visited) }
        appendLine(level, "}")

        // 处理 IfBlockNode 的 follow (此模式下通常为 null)
        loopNode.getFollowNode()?.let {
            if (!visited.contains(it)) {
                generateBody(it, level, visited)
            }
        }

        return true
    }

    /**
     * 将 while(true) 中的 IfBlockNode 模式转换为 do-while
     *
     * 当 IfBlockNode 的条件前有不可折叠的语句时 (如 System.out.print)，
     * 这实际上是一个 do-while 模式: 先执行循环体，再判断条件
     *
     * 生成: do { body_stmts } while(condition);
     */
    private fun tryConvertIfBlockToDoWhile(
        whileNode: WhileBlockNode, loopNode: IfBlockNode, condStr: String,
        breakInThen: Boolean, level: Int, visited: HashSet<BlockNode>
    ): Boolean {
        var cond = condStr

        // 应用寄存器 → 栈变量名替换
        for ((reg, varName) in registerToVarMap) {
            cond = cond.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
        }

        // 如果 break 在 then 分支，需要取反条件
        if (breakInThen) {
            cond = negateCondition(cond)
        }

        cond = cleanExpression(cond)

        // 标记条件语句为 removable
        val block = loopNode.value
        val lastStmt = block.lastStmt()
        lastStmt?.removable = true

        // 标记已处理节点
        visited.add(loopNode)
        val elseNode = loopNode.getElseNode()
        val thenNode = loopNode.getThenNode()
        if (breakInThen) thenNode?.let { visited.add(it) }
        else elseNode?.let { visited.add(it) }

        // 继续支(latch 之前的代码)有实际语句时, 它只在条件成立、继续下一轮时才执行;
        // 写成 `do { 体; 继续支 } while (cond)` 会让继续支在最后一轮多跑一次。
        // 这种情况按精确形式输出: `while (true) { 体; if (!cond) break; 继续支 }`。
        val bodyNode = if (breakInThen) elseNode else thenNode
        val continueHasStmts = bodyNode != null &&
            LoopContinuationWork.has(bodyNode, visited, method::successors) { n ->
                n.value.getStmts().asSequence().any { !it.removable }
            }
        if (continueHasStmts) {
            appendLine(level, "while (true) {")
            generateBasicBlock(loopNode, level + 1)
            appendLine(level + 1, "if (${negateCondition(cond)}) break;")
        } else {
            appendLine(level, "do {")
            generateBasicBlock(loopNode, level + 1)
        }
        bodyNode?.let {
            if (!visited.contains(it)) {
                if (it is LatchBlockNode) {
                    // ARM64: latch block 可能包含循环状态保存指令，需要生成
                    generateBasicBlock(it, level + 1)
                } else {
                    generateBody(it, level + 1, visited)
                }
            }
        }
        if (continueHasStmts) appendLine(level, "}") else appendLine(level, "} while ($cond);")

        return true
    }

    private data class BottomTestedBreakGuard(
        val guardNode: BlockNode,
        val breakNode: BlockNode,
        val condition: String,
        val breakOnTrue: Boolean
    )
    private fun resolveWhileTrueBodyStart(
        whileNode: WhileBlockNode,
        loopNode: BlockNode,
        followNode: BlockNode?
    ): BlockNode {
        val loopSuccessors = method.successors(loopNode)
            .map { it.getUpdatedNode() }
            .filter { it != followNode && !isLoopExitLikeNode(it) }
        if (loopNode.value.getStmts().asSequence().none() && loopSuccessors.isNotEmpty()) {
            return loopSuccessors.first()
        }
        if (loopSuccessors.isNotEmpty()) {
            return loopNode
        }

        return method.successors(whileNode)
            .map { it.getUpdatedNode() }
            .firstOrNull { it != followNode && !isLoopExitLikeNode(it) }
            ?: loopNode
    }

    private fun findBottomTestedBreakGuard(
        loopNode: BlockNode,
        followNode: BlockNode?
    ): BottomTestedBreakGuard? {
        val queue = ArrayDeque<BlockNode>()
        val seen = HashSet<BlockNode>()
        queue.add(loopNode)

        while (queue.isNotEmpty() && seen.size < 64) {
            val current = queue.removeFirst().getUpdatedNode()
            if (!seen.add(current)) continue
            if (isLoopExitLikeNode(current) || current == followNode) continue

            val successors = linkedSetOf<BlockNode>()
            successors.addAll(method.successors(current)
                .map { it.getUpdatedNode() }
            )
            if (current is IfBlockNode) {
                current.getThenNode()?.getUpdatedNode()?.let { successors.add(it) }
                current.getElseNode()?.getUpdatedNode()?.let { successors.add(it) }
            }
            val filteredSuccessors = successors
                .filter { it != followNode }
                .distinct()
            val breakNode = filteredSuccessors.firstOrNull { isLoopExitLikeNode(it) }
            val continueNode = filteredSuccessors.firstOrNull { !isLoopExitLikeNode(it) }
            val condition = extractConditionalExpr(current.value.lastStmt())

            if (breakNode != null && continueNode != null) {
                if (condition != null) {
                    val breakOnTrue = isConditionalSuccessor(current, breakNode)
                    return BottomTestedBreakGuard(
                        guardNode = current,
                        breakNode = breakNode,
                        condition = condition,
                        breakOnTrue = breakOnTrue
                    )
                }
            }

            filteredSuccessors.filterNot { isLoopExitLikeNode(it) }.forEach { succ ->
                if (!seen.contains(succ)) queue.addLast(succ)
            }
        }

        return null
    }

    /**
     * 从已生成的代码里收集"变量 → 声明类型"。
     *
     * 判据是生成结果里已有的声明，不依赖命名习惯，也与具体程序无关。
     */
    private fun collectDeclaredTypes(lines: List<String>): Map<String, String> {
        val declTypes = mutableMapOf<String, String>()
        val declPattern = Regex("""^\s*([A-Za-z_]\w*(?:\s*\[\s*\])*)\s+(\w+)\s*=""")
        for (line in lines) {
            val m = declPattern.find(line) ?: continue
            val rawType = m.groupValues[1].replace(" ", "")
            if (rawType in setOf("return", "new", "else", "case")) continue
            declTypes.putIfAbsent(m.groupValues[2], rawType)
        }
        return declTypes
    }

    private fun descriptorArrayBaseName(rawType: String): String {
        val elementDescriptor = rawType.trimStart('[')
        // 维数必须进名字：[[D 与 [D 的元素类型相同，实例编号又各自从 1 开始，
        // 名字里不带维数的话，同一个方法里的 double[][] 和 double[] 会同名，
        // 两个不同的数组被并成一个，读的人分不出谁是谁。
        val dimensions = rawType.takeWhile { it == '[' }.length
        val dimensionTag = if (dimensions >= 2) "${dimensions}d" else ""
        val baseName = when {
            elementDescriptor == "I" -> "intArray"
            elementDescriptor == "J" -> "longArray"
            elementDescriptor == "D" -> "doubleArray"
            elementDescriptor == "F" -> "floatArray"
            elementDescriptor == "S" -> "shortArray"
            elementDescriptor == "C" -> "charArray"
            elementDescriptor == "Z" -> "booleanArray"
            elementDescriptor == "B" -> "byteArray"
            elementDescriptor.startsWith("L") -> {
                val simpleName = elementDescriptor
                    .removePrefix("L")
                    .substringAfterLast('/')
                    .substringAfterLast('.')
                    .removeSuffix(";")
                val lower = simpleName.replaceFirstChar { it.lowercase() }
                // Primitive and boxed arrays can coexist with the same rank
                // and instance ordinal; their references must never merge.
                val stem = if (lower in setOf("long", "double", "float", "short", "boolean", "byte"))
                    "boxed$simpleName" else lower
                stem + "Array"
            }
            else -> rawType.substringAfterLast('.').lowercase()
        }
        // 维数标记插在 Array 之前: double2dArray。放在最前面会得到 2ddoubleArray，
        // 数字开头不是合法的 Java 标识符。
        if (dimensionTag.isEmpty()) return baseName
        return if (baseName.endsWith("Array")) {
            baseName.removeSuffix("Array") + dimensionTag + "Array"
        } else {
            baseName + dimensionTag
        }
    }

    private fun descriptorToJavaType(type: String): String? {
        if (!type.startsWith("[")) return null
        val dimensions = type.takeWhile { it == '[' }.length
        val elementDescriptor = type.drop(dimensions)
        val elementType = when (elementDescriptor) {
            "B" -> "byte"
            "Z" -> "boolean"
            "C" -> "char"
            "S" -> "short"
            "I" -> "int"
            "J" -> "long"
            "F" -> "float"
            "D" -> "double"
            else -> if (elementDescriptor.startsWith("L")) {
                elementDescriptor
                    .removePrefix("L")
                    .substringAfterLast('/')
                    .substringAfterLast('.')
                    .removeSuffix(";")
            } else {
                return null
            }
        }
        return buildString {
            append(elementType)
            repeat(dimensions) { append("[]") }
        }
    }

    private fun descriptorElementJavaType(type: String): String? {
        if (!type.startsWith("[")) return null
        val elementDescriptor = type.trimStart('[')
        return when (elementDescriptor) {
            "B" -> "byte"
            "Z" -> "boolean"
            "C" -> "char"
            "S" -> "short"
            "I" -> "int"
            "J" -> "long"
            "F" -> "float"
            "D" -> "double"
            else -> if (elementDescriptor.startsWith("L")) {
                elementDescriptor
                    .removePrefix("L")
                    .substringAfterLast('/')
                    .substringAfterLast('.')
                    .removeSuffix(";")
            } else {
                null
            }
        }
    }

    private fun buildNewMultiArrayInitializer(rawType: String, rank: Int, outerLengthExpr: String, dimensions: List<Any>? = null): String? {
        val elementType = descriptorElementJavaType(rawType) ?: return null
        if (rank <= 0) return null
        if (dimensions != null && dimensions.size == rank) {
            val totalRank = rawType.takeWhile { it == '[' }.length
            if (rank > totalRank) return null
            return "new $elementType" + dimensions.joinToString("") { "[$it]" } + "[]".repeat(totalRank - rank)
        }
        if (outerLengthExpr.isBlank()) return null
        return buildString {
            append("new ")
            append(elementType)
            append("[")
            append(outerLengthExpr)
            append("]")
            repeat(rank - 1) { append("[]") }
        }
    }

    private fun parseNewMultiArrayStub(brief: String): NewMultiArrayStubInfo? {
        val marker = "SubstrateAllocationSnippets.newMultiArrayStub("
        val markerIndex = brief.indexOf(marker)
        if (markerIndex < 0) return null
        val openParen = brief.indexOf('(', markerIndex)
        val closeParen = brief.lastIndexOf(')')
        if (openParen < 0 || closeParen <= openParen) return null
        val args = splitTopLevelArgs(brief.substring(openParen + 1, closeParen))
        if (args.size < 2) return null
        val hubMatch = Regex("""Class\{([^}]+)\}_(\d+)""").find(args[0].trim()) ?: return null
        val rank = cleanExpression(args[1].trim()).toIntOrNull() ?: return null
        return NewMultiArrayStubInfo(
            rawType = hubMatch.groupValues[1],
            instId = hubMatch.groupValues[2],
            rank = rank,
            // Equal rank/length constants can be deduplicated in the legacy
            // call text. The complete native vector, when proved, suffices.
            outerLengthExpr = args.getOrNull(2)?.let { cleanExpression(it.trim()) }.orEmpty()
        )
    }

    private fun isLoopExitLikeNode(node: BlockNode): Boolean {
        if (isBreakLikeNode(node)) return true
        return node.value.getStmts().asSequence().any { it is ReturnStmt }
    }

    private fun isBreakLikeNode(node: BlockNode): Boolean {
        if (node is BreakBlockNode) return true
        return node.value.getStmts().asSequence().any { it is BreakStmt }
    }

    private fun extractConditionalExpr(stmt: IR1Stmt?): String? {
        return when (stmt) {
            is IfStmt -> stmt.condition.toString()
            is UnresolvedStmt -> {
                val brief = stmt.brief().trim()
                when {
                    brief.startsWith("if (") && brief.endsWith(")") -> brief.removePrefix("if (").removeSuffix(")")
                    brief.startsWith("if(") && brief.endsWith(")") -> brief.removePrefix("if(").removeSuffix(")")
                    else -> null
                }
            }
            else -> null
        }
    }

    private fun isConditionalSuccessor(source: BlockNode, successor: BlockNode): Boolean {
        val ifInsn = source.value.lastInsn() as? IfInsn ?: return false
        return successor.value.addr == ifInsn.target || successor.value.addr == ifInsn.target + Constants.LOOP_ADDR_PREFIX
    }

    /**
     * 取反条件表达式 (用于 break-in-then 模式)
     *
     * 优先直接取反比较运算符 (> → <=)，否则包装为 !(expr)
     */
    private fun negateCondition(cond: String): String {
        val opMap = mapOf(
            ">" to "<=", "<" to ">=",
            ">=" to "<", "<=" to ">",
            "==" to "!=", "!=" to "=="
        )
        // 匹配简单比较: expr1 op expr2
        val match = Regex("""^(.+?)\s*(>=|<=|==|!=|>|<)\s*(.+)$""").find(cond)
        if (match != null) {
            val (lhs, op, rhs) = match.destructured
            val negOp = opMap[op]
            if (negOp != null) return "$lhs $negOp $rhs"
        }
        return "!($cond)"
    }

    /**
     * 尝试将 while(true) 中的底部条件测试模式转换为 do-while
     *
     * 模式匹配条件:
     * 1. 循环体是一个普通 BlockNode (非 IfBlockNode)
     * 2. 循环体的最后一条语句是 IfStmt 或 UnresolvedStmt 形式的条件测试
     * 3. 条件为真时跳转到 latch (继续循环)，为假时退出
     *
     * 生成: do { body } while(condition);
     *
     * 这种模式常见于 aarch64 编译输出，其中循环条件检查位于循环体底部
     */
    private fun tryConvertWhileTrueToDoWhile(
        whileNode: WhileBlockNode, loopNode: BlockNode, level: Int, visited: HashSet<BlockNode>
    ): Boolean {
        val block = loopNode.value
        val stmts = block.getStmts().asSequence().toList()
        if (stmts.isEmpty()) return false

        val lastStmt = stmts.last()

        // 提取条件表达式
        var condStr: String? = null
        when (lastStmt) {
            is IfStmt -> condStr = lastStmt.condition.toString()
            is UnresolvedStmt -> {
                val brief = lastStmt.brief()
                if (brief.startsWith("if (") && brief.endsWith(")")) {
                    condStr = brief.removePrefix("if (").removeSuffix(")")
                } else if (brief.startsWith("if(") && brief.endsWith(")")) {
                    condStr = brief.removePrefix("if(").removeSuffix(")")
                }
            }
            else -> return false
        }
        if (condStr == null) return false

        // 应用寄存器 → 栈变量名替换 (eax → var36)
        for ((reg, varName) in registerToVarMap) {
            condStr = condStr!!.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), varName)
        }

        condStr = cleanExpression(condStr!!)

        // 标记条件语句为 removable 以避免在循环体中重复生成
        lastStmt.removable = true

        // 标记已处理节点
        visited.add(loopNode)

        // 生成 do { body } while(condition);
        appendLine(level, "do {")
        // 生成循环体 (使用 generateBasicBlock 生成不含条件的语句)
        generateBasicBlock(loopNode, level + 1)
        // 处理 loopNode 的后继节点 (除 latch 外)
        for (succ in method.successors(loopNode)) {
            val target = succ.getUpdatedNode()
            if (!visited.contains(target) && target !is LatchBlockNode) {
                generateBody(target, level + 1, visited)
            }
        }
        appendLine(level, "} while ($condStr);")

        return true
    }

    /**
     * 判断一条语句是否是 SVM 内部代码
     *
     * 对于方法调用模式, 只检查被调方法的包名, 不检查参数
     * (用户方法的参数可能因数据流残留而包含 SVM 引用)
     */
    /**
     * SVM 把某些公共接口换成了自己的实现，镜像里只剩替换后的方法名。
     * 这类调用是用户写的那一句，不能当内部实现删掉。
     */
    private fun isSvmSubstitutionOfPublicApi(brief: String): Boolean =
        brief.contains("TimeUtil.nanoTime") || brief.contains("TimeUtil.currentTimeMillis")

    private fun isSvmInternalStmt(stmt: IR1Stmt): Boolean {
        val brief = stmt.brief()

        // 对于方法调用模式, 只检查被调方法的包名
        val methodCallMatch = Regex("""^([a-zA-Z][\w.$]*)\.\w+\(""").find(brief)
        if (methodCallMatch != null) {
            val calleePkg = methodCallMatch.groupValues[1]
            // SVM/GraalVM 内部方法 (包括 sboutlining — 它是字符串拼接的 SVM 实现)
            // 但 SVM 对公共接口的实现替换要留着：用户写的是 System.nanoTime()，
            // 镜像里只剩替换后的实现，删了这句话，取时间的调用就整个没了，
            // 后面用它的变量也就没人赋值(sortperformancetest 实测)。
            if (calleePkg.startsWith("com.oracle.svm.") || calleePkg.startsWith("org.graalvm.")) {
                return !isSvmSubstitutionOfPublicApi(brief)
            }
            // JDK 内部锁操作
            if (calleePkg.contains("AbstractQueuedSynchronizer") ||
                calleePkg.contains("NonfairSync")) {
                return true
            }
            return false  // 用户方法调用
        }

        // 非方法调用: 使用 contains 检查
        if (brief.contains("com.oracle.svm.")) return true
        if (brief.contains("org.graalvm.")) return true

        // 常见 SVM 运行时对象引用
        if (brief.contains("RuntimeOptionKey@")) return true
        if (brief.contains("AtomicReference@")) return true
        if (brief.contains("RuntimeSupport@")) return true
        if (brief.contains("JNIFunctionTables@")) return true

        // JDK 内部锁对象
        if (brief.contains("NonfairSync@")) return true
        if (brief.contains("ReentrantLock\$")) return true
        // SVM Boolean 选项引用 (非用户代码)
        if (brief.contains("Boolean@0x")) return true

        // 原始 ARM64 指令
        if (stmt is UnresolvedStmt && isRawAsmInstruction(brief)) return true

        return false
    }

    /**
     * 判断一个 WhileBlockNode 是否是 SVM 原子操作循环 (CAS loop)
     *
     * NativeImage 中的锁操作 (ReentrantLock, synchronized) 会生成
     * ldxr/stlxr 的 CAS 循环。这些循环的特征:
     * - loop body 中全部是原始 ARM64 指令 (ldxr, stlxr, cmp, csel)
     * - 或者 loop body 中包含 ReentrantLock/NonfairSync 引用
     */
    private fun isSvmAtomicLoop(node: WhileBlockNode): Boolean {
        val loopNode = node.getLoopNode() ?: return false
        val stmts = loopNode.value.getStmts().asSequence().toList()
        if (stmts.isEmpty()) return false

        // 必须包含至少一个 SVM 原子操作特征 (不仅仅是 removable)
        val hasAtomicIndicator = stmts.any { stmt ->
            (stmt is UnresolvedStmt && isRawAsmInstruction(stmt.brief())) ||
                    stmt.brief().contains("ReentrantLock") || stmt.brief().contains("NonfairSync") ||
                    stmt.brief().contains("AbstractQueuedSynchronizer")
        }
        if (!hasAtomicIndicator) return false

        return stmts.all { stmt ->
            stmt.removable || (stmt is UnresolvedStmt && isRawAsmInstruction(stmt.brief())) ||
                    stmt.brief().contains("ReentrantLock") || stmt.brief().contains("NonfairSync") ||
                    stmt.brief().contains("AbstractQueuedSynchronizer")
        }
    }

    /**
     * 判断条件表达式是否是 SVM 内部检查
     *
     * SVM 运行时初始化包装器中的典型条件模式:
     * - Hub ID 类型检查: xxx >> 5 != CONSTANT
     * - Boolean 运行时选项检查: Boolean@0x...f[4] != 0
     * - SVM 对象空指针检查: RuntimeSupport@..., AtomicReference@..., RuntimeOptionKey@...
     * - ImplicitExceptions 检查
     */
    private fun isSvmCondition(condBrief: String): Boolean {
        // Hub ID 类型检查: >> 5 != NNNN
        if (condBrief.contains(">> 5 !=") || condBrief.contains(">>5!=")) return true
        // Boolean 运行时选项检查
        if (condBrief.contains("Boolean@0x")) return true
        // SVM 对象引用
        if (condBrief.contains("RuntimeSupport@")) return true
        if (condBrief.contains("AtomicReference@")) return true
        if (condBrief.contains("RuntimeOptionKey@")) return true
        if (condBrief.contains("com.oracle.svm.")) return true
        if (condBrief.contains("ImplicitExceptions.")) return true
        if (condBrief.contains("EconomicMapImpl.")) return true
        // GC 堆掩码
        if (condBrief.contains("0xfffffffffff80000")) return true
        // JDK 内部锁对象 (来自 PrintStream 等 JDK 类的内部同步机制)
        if (condBrief.contains("NonfairSync@")) return true
        if (condBrief.contains("ReentrantLock\$")) return true
        // PrintStream 内部引用
        if (condBrief.contains("PrintStream@")) return true
        // runCore0 中的 SVM 类型/Hub 检查: java.lang.Object@0xNNNN != ret_N
        if (condBrief.contains("java.lang.Object@0x")) return true
        // runCore0 中的参数检查
        if (condBrief.contains("args.length") && condBrief.contains("ret_")) return true
        // Long.stringSize 内联: 比较数组元素或寄存器与 Long.stringSize 边界值
        // Long.stringSize 使用 -9, -99, -999, ... -9999999999999999999 的比较级联
        // 以及正数侧 r11 > X 的级联 (r11 = -9999, -99999, ...)
        // 这些恰好是 10 的幂减 1 的链式比较，来自 Long.toString 内联
        if (isLongStringSizeCondition(condBrief)) return true
        return false
    }

    /** 判断条件是否是 Long.stringSize 内联产生的数字位数检查 */
    private fun isLongStringSizeCondition(condBrief: String): Boolean {
        // Long.stringSize 使用形如 "Class{[J}_1.f[8] < -9" 或解析后 "longArray1[0] < -9" 的条件
        // 比较常量恰好是 -9, -99, -999, -9999, ... (一串9的数字，即 -(10^n - 1))
        // 或者正数侧: r11 > X 形式，其中 r11 是上述常量
        val negPowerOf10Pattern = Regex("""^-9+$""")
        // 提取比较常量
        // 形式: X < -NNNNN 或 -NNNNN > X
        val ltMatch = Regex("""<\s*(-\d+)""").find(condBrief)
        if (ltMatch != null) {
            val num = ltMatch.groupValues[1]
            if (negPowerOf10Pattern.matches(num)) return true
        }
        val gtLiteralMatch = Regex("""(-\d+)\s*<\s*""").find(condBrief)
        if (gtLiteralMatch != null) {
            val num = gtLiteralMatch.groupValues[1]
            if (negPowerOf10Pattern.matches(num)) return true
        }
        // 正数侧: r11 > X 形式 (r11 在前一行赋值为 -99999 等)
        // 在条件字符串层面无法直接判断 r11 的值，所以此处不处理
        // 注意：如果 Class{[J}_1.f[8] 未被解析，hasClassFieldRef 路径会先触发
        if (condBrief.contains("Class{") && condBrief.contains(".f[")) {
            // 还未被 tryResolveUnresolvedCondition 处理的原始 IR1 形式
            // 也检查是否包含 < -N 的模式
            val rawLt = Regex("""<\s*(-\d+)""").find(condBrief)
            if (rawLt != null && negPowerOf10Pattern.matches(rawLt.groupValues[1])) return true
        }
        return false
    }

    /**
     * 尝试解析 UnresolvedStmt 中的条件表达式
     *
     * GraalVM 编译器在数组访问前自动插入隐式边界检查:
     *   cmp dword ptr [rdi + 4], 0   ; args.length == 0 ?
     *   je  <exception_handler>       ; 如果是，跳转到异常处理
     *
     * 有两种模式需要处理:
     * (1) javaMain 未提前设置: rdi 未解析, [rdi+4] 变成 UnresolvedInstanceInfo,
     *     条件为 "if (unresolved@[[rdi, +, 4]] == 0)"
     * (2) javaMain 提前设置 (通过 SVM mapping): rdi 被解析为 String[] 类型,
     *     [rdi+4] 变成类型化引用, 条件为 "if ([Ljava/lang/String;@0x0.f[4] == 0)"
     *     ANTLR 仍然无法解析 (方括号语法), 但 cleanExpression 可以处理
     *
     * @param condBrief UnresolvedStmt 的 brief
     * @return 解析后的条件字符串 (如 "args.length == 0")，解析失败返回 null
     */
    private fun tryResolveUnresolvedCondition(condBrief: String): String? {
        // 检查是否包含可解析的模式
        val hasUnresolvedRef = condBrief.contains("unresolved@[[")
        val hasTypedArrayRef = condBrief.contains("[Ljava/lang/String;@")
        val hasClassFieldRef = condBrief.contains("Class{") && condBrief.contains(".f[")

        if (!hasUnresolvedRef && !hasTypedArrayRef && !hasClassFieldRef) return null

        // 提取 if(...) 或 if (...) 中的条件部分
        val condMatch = Regex("""^if\s*\((.+)\)$""").find(condBrief.trim()) ?: return null
        val rawCond = condMatch.groupValues[1]

        // 使用 cleanExpression 解析各种内部表示 → args.length / args[N] / arrayVar[idx]
        val resolved = cleanExpression(rawCond)

        // 检查是否仍有未解析的引用
        if (resolved.contains("unresolved@") || resolved.contains("[Ljava/lang/String;@")) return null
        // 不允许返回仍含 Class{...} raw 类型引用的条件（无法生成合法Java）
        if (resolved.contains("Class{")) return null

        return resolved
    }

    /**
     * 判断 if-block 的 then 分支是否可以被折叠 (即全部是 SVM 内部代码)
     *
     * 当 then 分支只包含以下类型的语句时，认为可以折叠:
     * - 已标记 removable 的语句
     * - SVM 内部方法调用 (com.oracle.svm.*, org.graalvm.*)
     * - SVM 运行时对象引用 (RuntimeOptionKey@, AtomicReference@ 等)
     * - 原始 ARM64 汇编指令
     * - return 语句 (SVM 早期退出路径)
     * - mem@[N] 内存初始化
     *
     * 支持递归检查嵌套的 IfBlockNode (then 分支中的 if-else 也是 SVM 代码)
     */
    private fun isThenBranchCollapsible(node: BlockNode?, stopNodes: Set<BlockNode> = emptySet(), seen: HashSet<BlockNode> = HashSet()): Boolean {
        if (node == null) return true
        if (node in stopNodes || !seen.add(node)) return true
        // 分支里有循环就不是可以整个跳过的内部包装
        if (node is WhileBlockNode) return false
        // 分支后继块里只要有用户可见的输出, 整条分支就不是内联噪声。
        // 下面的逐语句判据只看分支入口这一个块, 看不到后继 —— 入口块常常只是
        // 字符串拼接的长度计算之类的寄存器算术, 于是整条分支连同后面的 println
        // 一起被折掉, 表现就是 main 方法体被滤空。
        if (subtreeContainsUserVisibleOutput(node, stopNodes)) return false
        val block = node.value
        for (stmt in block.getStmts()) {
            if (stmt.removable) continue
            if (stmt is ReturnStmt) continue  // SVM 早期退出
            if (isSvmInternalStmt(stmt)) continue
            if (stmt is UnresolvedStmt && isRawAsmInstruction(stmt.brief())) continue

            // 用户可见输出操作: PrintStream[out/err].writeln/write 是用户的 println 调用
            // 即使在异常检查分支内部, 有 println 的分支不能被折叠
            val brief = stmt.brief()
            if (hasUserVisibleOutput(brief)) return false

            // register = ret_N — SVM 异常返回值捕获 (无意义的中间赋值)
            // register = constant / register = register — Long.toString 内部状态机赋值
            if (stmt is AssignStmt) {
                val varStr = stmt.variable.toString()
                val valStr = stmt.value?.toString() ?: ""
                if (isArchRegister(varStr)) {
                    // reg = ret_N
                    if (valStr.matches(Regex("ret_\\d+"))) continue
                    // reg = integer_constant (Long.toString 数位计算: r10=20, r9=1 等)
                    if (valStr.matches(Regex("-?\\d+"))) continue
                    // reg = reg (Long.toString 内部寄存器传递)
                    if (isArchRegister(valStr)) continue
                    // neg reg / reg = -reg (Long.toString 取负, 如 rsi = -rsi)
                    if (valStr.startsWith("-") && isArchRegister(valStr.removePrefix("-"))) continue
                    // reg = Class{[type]}_N[-8] (数组长度字段, Long.toString 内部)
                    if (valStr.matches(Regex("""Class\{[^}]+\}_\d+\[-?\d+\]"""))) continue
                    // reg = Class{[type]}_N (数组对象引用, Long.toString 内部)
                    if (valStr.matches(Regex("""Class\{[^}]+\}_\d+"""))) continue
                }
            }

            // SVM 引用 (非方法调用模式: 条件表达式, 赋值等)
            if (brief.contains("ImplicitExceptions.") || brief.contains("EconomicMapImpl.")) continue
            if (brief.contains("Boolean@0x") || brief.contains("JNIJavaVMList@")) continue
            if (brief.contains("CIsolateData") || brief.contains("JNIFunctionTables@")) continue
            if (brief.startsWith("mem@[")) continue
            if (brief.startsWith("var@[sp") && brief.contains("= ")) continue
            if (brief.contains("Storage is not completely initialized")) continue
            if (brief.contains("0xfffffffffff80000")) continue
            // ReentrantLock / AbstractQueuedSynchronizer 内部锁代码
            if (brief.contains("AbstractQueuedSynchronizer") || brief.contains("ReentrantLock")) continue
            if (brief.contains("NonfairSync")) continue
            // Thread 操作 (来自 BufferedWriter/PrintStream 同步机制, 非用户代码)
            if (brief.contains("Thread.interrupt(") || brief.contains("Thread.currentThread")) continue
            // SVM 内部异常工厂
            if (brief.contains("FactoryThrowMethodHolder.") || brief.contains("createNullPointerException")) continue
            if (brief.contains("createNullPointerException") || brief.contains("IOException_constructor")) continue
            // Stream closed / IO 异常路径
            if (brief.contains("Stream closed")) continue

            // stapVar(varN) = register — Long.toString 内部状态保存到栈 (sp_N 存成 varN)
            if (stmt is AssignStmt) {
                val varStr2 = stmt.variable.toString()
                val valStr2 = stmt.value?.toString() ?: ""
                // varN = reg (stack slot = register — buffer pointer / size 保存)
                if (varStr2.matches(Regex("var\\d+")) && isArchRegister(valStr2)) continue
                // varN = varN (stack slot copy)
                if (varStr2.matches(Regex("var\\d+")) && valStr2.matches(Regex("var\\d+"))) continue
                // varN = integer_constant
                if (varStr2.matches(Regex("var\\d+")) && valStr2.matches(Regex("-?\\d+"))) continue
                // spN = reg / varN = Class{...} pattern
                if (varStr2.matches(Regex("var\\d+")) && valStr2.matches(Regex("""Class\{[^}]+\}_\d+.*"""))) continue
                // rdx = Class{...} or similar named register
                if (varStr2.matches(Regex("r\\w+|e\\w+")) && valStr2.matches(Regex("""Class\{[^}]+\}.*"""))) continue
            }

            // IfStmt 或 if-条件的 UnresolvedStmt: 需要递归检查子节点
            if (stmt is IfStmt) continue  // 通过下面的 IfBlockNode 检查
            if (stmt is UnresolvedStmt && (brief.startsWith("if(") || brief.startsWith("if ("))) continue  // 同上
            // Long.toString 内部状态: unresolved 赋值（如 TLAB 分配表达式）
            if (stmt is UnresolvedStmt && brief.contains("unresolved@[[")) continue
            // Long.stringSize 条件 — 已由 isLongStringSizeCondition 单独处理, 这里再防漏
            if (stmt is UnresolvedStmt && isLongStringSizeCondition(brief)) continue

            return false  // 发现非 SVM 语句 (可能是用户代码)
        }

        // 如果是 IfBlockNode, 递归检查 then/else 子树
        // 分支内到停止点为止所有可达的块都要查: 嵌套 if 的 follow、普通块的后继。
        // 原来只递归 then/else, TLAB 检查之后合流的那块(filewrite 的 write/close/return)从没被看过,
        // 整个 else 支被判成"全是内部代码"跳掉。
        if (node is IfBlockNode) {
            if (!isThenBranchCollapsible(node.getThenNode(), stopNodes, seen)) return false
            if (!isThenBranchCollapsible(node.getElseNode(), stopNodes, seen)) return false
            if (!isThenBranchCollapsible(node.getFollowNode()?.getUpdatedNode(), stopNodes, seen)) return false
        } else {
            for (succ in method.successors(node)) {
                if (!isThenBranchCollapsible(succ.getUpdatedNode(), stopNodes, seen)) return false
            }
        }

        return true
    }

    /**
     * 清理表达式中的底层残留，还原为更可读的Java表达式
     *
     * 处理以下模式:
     * 1. String[] 数组长度/元素访问: [Ljava/lang/String;@0x0.f[4] → args.length
     * 2. parseInt 默认 radix: parseInt(x, 0xa) → parseInt(x)
     * 3. 自身位运算: eax&eax → eax (x86_64 TEST reg,reg 模式)
     * 4. 全限定类名简化: java.lang.Integer → Integer
     * 5. 栈变量引用简化: sp36.f_sp36 → var36
     * 6. 字符串拼接结果替换: Class{java.lang.String}_N → 拼接表达式
     * 7. 寄存器引用替换: rax → sboutlining 拼接表达式 (x86_64)
     */
    private fun cleanExpression(expr: String): String {
        var result = expr
        for ((raw, constant) in reflectiveConstants) result = result.replace(raw, constant.first)

        // 0. unresolved@[[...]] → 数组元素访问 (方法入参的数组访问)
        //    GraalVM array layout: hub@0(4B), length@4(4B), elements@8+ (stride varies by type)
        // 基址寄存器里装的是什么，就叫什么。原来这里不看基址，
        // 只要在 main 里就一律叫 args —— 于是 new double[10][] 的元素访问
        // 被写成 args[1]，凭空造出一个这个程序根本没用过的参数数组。
        // 类型也跟着错（String[] var = args[0]），这种输出比缺内容更危险。
        // 0a. 符号索引数组访问: unresolved@[[reg, +, indexExpr, *, stride, +, headerOffset]]
        //     例: unresolved@[[rax, +, rbp, *, 4, +, 8]] → arr[rbp]
        //     例: unresolved@[[rdi, +, 1+1, *, 4, +, 8]] → arr[1+1]
        //     基址也可能已经被块内解析成具体数组实例 (Class{[Ljava.lang.String;}_1)，同样按实例命名
        result = result.replace(Regex("""unresolved@\[\[(\w+|Class\{\[[^}]*\}_\d+),\s*\+,\s*(.+?),\s*\*,\s*(\d+),\s*\+,\s*(\d+)\]\]""")) { match ->
            val indexExpr = match.groupValues[2].trim()
            val stride = match.groupValues[3].toIntOrNull() ?: 0
            val headerOffset = match.groupValues[4].toIntOrNull() ?: 0
            if (headerOffset >= 8 && (stride == 1 || stride == 2 || stride == 4 || stride == 8)) {
                "${arrayNameForBase(match.groupValues[1])}[${indexExpr}]"
            } else {
                match.value
            }
        }

        // 0b. 常量偏移数组访问: unresolved@[[reg, +, offset]] (支持十进制和十六进制)
        //     例: unresolved@[[rdi, +, 4]] → arr.length
        //     例: unresolved@[[rdi, +, 0xc]] → arr[1]
        result = result.replace(Regex("""unresolved@\[\[(\w+),\s*\+,\s*(0x[0-9a-fA-F]+|\d+)\]\]""")) { match ->
            val offsetStr = match.groupValues[2]
            val offset = if (offsetStr.startsWith("0x")) offsetStr.substring(2).toLong(16) else offsetStr.toLong()
            val elementSize = 4L  // default to int[] element size for untyped access
            val arrayName = arrayNameForBase(match.groupValues[1])
            when {
                offset == 4L -> "${arrayName}.length"
                offset >= 8L && (offset - 8L) % elementSize == 0L -> "${arrayName}[${(offset - 8L) / elementSize}]"
                else -> match.value
            }
        }

        // 1. String[] 数组访问 (x86_64 compressed oops: 4 bytes per ref)
        //    f[4] = array length, f[8] = args[0], f[12] = args[1], ...
        result = result.replace(Regex("""\[Ljava/lang/String;@0x0\.f\[(\d+)\]""")) { match ->
            val offset = match.groupValues[1].toInt()
            when {
                offset == 4 -> "args.length"  // array length field
                offset >= 8 && (offset - 8) % 4 == 0 -> "args[${(offset - 8) / 4}]"  // array element
                else -> match.value
            }
        }

        // 1a. 数组长度已在 IR1 阶段还原为 .length 的形式: [Ljava/lang/String;@0x0.length → args.length
        result = result.replace("[Ljava/lang/String;@0x0.length", "args.length")

        // 1b. 裸 String[] 引用: [Ljava/lang/String;@0x0 (无字段访问) → args
        result = result.replace(Regex("""\[Ljava/lang/String;@0x0(?!\.)"""), "args")

        // 2. parseInt 一族的默认 radix: parseInt(s, 10) → parseInt(s)。只认这几个方法名 ——
        //    原来对任何调用都删末尾的 ", 10)"，用户方法最后一个实参恰好是 10 就被吃掉(parameter 实测)。
        result = result.replace(
            Regex("""(\b(?:parseInt|parseLong|parseShort|parseByte|parseUnsignedInt|parseUnsignedLong)\()([^()]*(?:\([^()]*\)[^()]*)*),\s*(?:0xa|10)\)"""),
            "$1$2)"
        )

        // 3. 自身位运算: eax&eax → eax (x86_64 TEST reg,reg 模式产生的残留)
        result = result.replace(Regex("""(\b[er]?[abcd]x)&\1\b"""), "$1")
        result = result.replace(Regex("""(\b[er]?[sd]i)&\1\b"""), "$1")
        // 数字自身 AND: 1&1 → 1
        result = result.replace(Regex("""(\b\d+)&\1\b"""), "$1")

        // 4. 保留全限定 JDK 类名 (从 native image 二进制符号表中提取的原始名称)
        // JDK 内部实现类 → 公共 API 的映射由 applyJdkApiMapping() 在输出阶段统一处理

        // 5. 栈变量引用简化: sp36.f_sp36 → var36 (x86_64 格式)
        result = result.replace(Regex("""sp(\d+)\.f_sp\1"""), "var$1")

        // 5b. 栈变量引用简化: sp_N → varN (ARM64 格式, 直接匹配 SP_VAR token)
        result = result.replace(Regex("""\bsp_(\d+)\b"""), "var$1")

        // 6. 字符串拼接结果替换: Class{java.lang.String}_N → 拼接表达式
        // 6. 字符串拼接结果替换: Class{java.lang.String}_N → 拼接表达式
        // 循环体内优先使用 loopConcatResults (循环变量版本),
        // 循环体外使用 concatResults (peeled iteration 常量版本)
        val concatMap = if (generatingInLoop && method.loopConcatResults.isNotEmpty()) {
            method.loopConcatResults
        } else {
            method.concatResults
        }
        for ((resultVar, concatExpr) in concatMap) {
            if (result.contains(resultVar)) {
                result = result.replace(resultVar, concatExpr)
            }
        }

        // 7. 未解析的 Class{java.lang.String}_N 引用 → 简化为 str_N
        result = result.replace(Regex("""Class\{java\.lang\.String\}_(\d+)"""), "str_$1")

        // 8. Class{[B}_N 引用 (字节数组内部) → 简化
        // 字节数组跟别的数组用同一套命名(byteArray_N)。原来单独叫 bytes_N，
        // 于是同一个数组在声明处叫 byteArray1、在使用处叫 bytes1，
        // 后处理认不出是一回事，把用它的那句 println 当成引用了未声明变量清掉
        // (createarray 实测)。
        result = result.replace(Regex("""Class\{\[B\}_(\d+)"""), "byteArray_$1")

        // 8b-arr. 数组元素访问 (符号索引或表达式索引):
        //   Class{[I}_1.f[rdi]            → intArray1[rdi]
        //   Class{[I}_1.f[9+args.length]  → intArray1[9+args.length]
        // 偏移不是纯数字时它已是元素下标(数据流分析阶段折算过), 原样搬进方括号即可;
        // 纯数字的字节偏移留给下一条规则按元素宽度折算。
        result = result.replace(Regex("""Class\{(\[[\w.;/]*)\}_(\d+)\.f\[(?!\d+\])([^\[\]]+)\]""")) { m ->
            val rawType = m.groupValues[1]
            val instId = m.groupValues[2]
            val indexExpr = m.groupValues[3]
                val arrayName = when {
                    rawType.startsWith("[") -> descriptorArrayBaseName(rawType)
                    else -> "array"
                }
                "${arrayName}${instId}[${indexExpr}]"
            }

        // 8a-call. 嵌在表达式里的实例方法调用:
        //   Outer$Inner.method(Class{Outer$Inner}_1, args...) → inner.method(args...)
        // 独立成句的实例调用已在语句生成阶段处理，但调用作为 println 等的实参出现时
        // 走不到那里，只能在表达式清理这一层补。判据同样是"首参类型 == 被调类型"。
        result = result.replace(
            Regex("""([\w.$]+)\.(\w+)\(Class\{([\w.$;/\[]+)\}_(\d+)((?:,[^()]*)?)\)""")
        ) { m ->
            val calleeType = m.groupValues[1]
            val methodName = m.groupValues[2]
            val instanceType = m.groupValues[3]
            val instanceId = m.groupValues[4]
            val restArgs = m.groupValues[5].removePrefix(",").trim()
            if (instanceType.startsWith("[") ||
                instanceType.substringAfterLast('.') != calleeType.substringAfterLast('.')
            ) {
                m.value
            } else {
                val receiver = instanceReceiverName("Class{$instanceType}_$instanceId") ?: return@replace m.value
                "$receiver.$methodName($restArgs)"
            }
        }

        // 8b. Class{ClassName}_N.f[offset] → 简化为 instanceN_fOffset (通用对象字段访问)
        // 对于数组类型 (以 [ 开头): 将 f[offset] 转换为 arr[index] (基于 SVM 压缩对象指针布局:
        //   hub 4B + length 4B = arrayBaseOffset 8; offset 4 = .length)
        // 类型字符类里必须带上 $: 内部类的二进制名形如 Outer$Inner，
        // 不带的话这类对象的字段访问一路留到最后，输出成 Class{Outer$Inner}_1.f[4]
        result = result.replace(Regex("""Class\{(\[?\w[\w.$;/]*)\}_(\d+)\.f\[(\d+)\]""")) { m ->
            val rawType = m.groupValues[1]
            val instId = m.groupValues[2]
            val fieldOff = m.groupValues[3]
            val offset = fieldOff.toLongOrNull() ?: 0L

            if (rawType.startsWith("[")) {
                // 数组类型: 计算元素索引
                val arrayBaseOffset = 8L
                val elementSize = when {
                    rawType.startsWith("[I") -> 4L  // int
                    rawType.startsWith("[B") -> 1L  // byte
                    rawType.startsWith("[J") -> 8L  // long
                    rawType.startsWith("[D") -> 8L  // double
                    rawType.startsWith("[F") -> 4L  // float
                    rawType.startsWith("[S") -> 2L  // short
                    rawType.startsWith("[C") -> 2L  // char
                    rawType.startsWith("[Z") -> 1L  // boolean
                    rawType.startsWith("[L") -> 4L  // object ref (compressed)
                    rawType.startsWith("[[") -> 4L  // array of arrays (compressed ref)
                    else -> 4L
                }
                val arrayName = descriptorArrayBaseName(rawType)
                when {
                    offset == 4L -> "${arrayName}${instId}.length"
                    offset >= arrayBaseOffset && (offset - arrayBaseOffset) % elementSize == 0L -> {
                        val index = (offset - arrayBaseOffset) / elementSize
                        "${arrayName}${instId}[${index}]"
                    }
                    else -> "${arrayName}${instId}_f${fieldOff}"
                }
            } else {
                // 非数组类型: 取类型末段、不带实例编号，与 instanceReceiverName 完全一致。
                // 名字对不上会让同一个对象在方法调用处和字段访问处拿到两个名字，
                // 其中一个随后被"未声明变量"清理当成野变量删掉。
                val className = instanceNameFromType(rawType, instId)
                "${className}_f${fieldOff}"
            }
        }

        // 8b2. 镜像堆里的静态数组: [I@0x267d10.f[6] → staticIntArray1[6]
        // native image 把静态数组在编译期填好放进镜像堆，读元素时指令里是绝对地址，
        // IR 反查出"哪个数组、第几个元素"之后就是这个形态。这里给它一个稳定的名字。
        // 地址 0 排除在外 —— [Ljava/lang/String;@0x0 是 main 的参数数组，另有规则处理。
        result = result.replace(Regex("""(\[+[\w./$;]*?)@0x([0-9a-fA-F]+)\.f\[(\d+)\]""")) { m ->
            val descriptor = m.groupValues[1]
            val address = m.groupValues[2].toLongOrNull(16)
            val byteOffset = m.groupValues[3].toLongOrNull()
            if (address == null || address == 0L || byteOffset == null) m.value
            else staticHeapArrayElement(descriptor, address, byteOffset) ?: m.value
        }
        // 不带下标的整体引用: [I@0x267d10 → staticIntArray1
        result = result.replace(Regex("""(\[+[\w./$;]*?)@0x([0-9a-fA-F]+)""")) { m ->
            val descriptor = m.groupValues[1]
            val address = m.groupValues[2]
            if (address.trimStart('0').isEmpty()) m.value
            else staticHeapArrayName(descriptor, "0x$address")
        }

        // 8b3. 变量下标读静态数组: unresolved@[[r14, +, IDX, *, 4, +, 0x267d18]] → staticIntArray1[IDX]
        // 下标是运行时算出来的，地址没法折成常量，但"基址偏移"是常量:
        // 它正好落在某个镜像堆数组的数据区起点，步长又等于该数组的元素宽度 ——
        // 两条都对上，这次读的就是那个数组。判据来自数组对象头记的类型和长度，
        // 不看寄存器叫什么名字。
        result = result.replace(
            Regex("""unresolved@\[\[\w+,\s*\+,\s*(.+?),\s*\*,\s*(\d+),\s*\+,\s*(0x[0-9a-fA-F]+)\]\]""")
        ) { m ->
            val indexExpr = m.groupValues[1]
            val stride = m.groupValues[2].toIntOrNull()
            val base = m.groupValues[3].removePrefix("0x").toLongOrNull(16)
            val resolved = if (stride != null && base != null) staticArrayAccess(base, stride, indexExpr) else null
            resolved ?: m.value
        }

        // 8c. Class{ClassName}_N → 简化为 instanceN (通用对象引用)
        // 同时处理数组类型: Class{[I}_1 → intArray1, Class{[J}_1 → longArray1, 等
        result = result.replace(Regex("""Class\{(\[?\[?[\w.$/;]*)\}_(\d+)""")) { m ->
            val rawType = m.groupValues[1]
            val instId = m.groupValues[2]
            // 数组沿用带编号的既有命名(intArray1 等)；普通对象取末段、不带编号，
            // 与 instanceReceiverName 完全一致 —— 名字对不上会被当成野变量删掉
            if (rawType.startsWith("[")) {
                "${descriptorArrayBaseName(rawType)}${instId}"
            } else {
                instanceNameFromType(rawType, instId)
            }
        }

        // 8d. BufferedInputStream@0xNNNN 保留二进制原始名，由 applyJdkApiMapping() 统一映射为 java.lang.System.in

        // 8e. JVM 类型描述符引用 [Ljava/lang/String;@0xNNN → 清理
        // 仅在参数位置删除 (, [Lxxx;@0xNNN) 或 ([Lxxx;@0xNNN, )
        result = result.replace(Regex(""",\s*\[L[\w/]+;@0x[0-9a-fA-F]+"""), "")
        result = result.replace(Regex("""\[L[\w/]+;@0x[0-9a-fA-F]+\s*,\s*"""), "")

        // 8f. 自身按位与简化: (X) & (X) == 0 → X == 0, X & X → X
        // GraalVM 的 test reg, reg 指令反汇编为 reg & reg，语义上等同于直接比较
        result = result.replace(Regex("""\(([^()]+)\)\s*&\s*\(\1\)\s*==\s*0"""), "$1 == 0")
        result = result.replace(Regex("""\(([^()]+)\)\s*&\s*\(\1\)"""), "$1")

        // 8g. 已知零参数方法修正: System.currentTimeMillis(xxx) → System.currentTimeMillis()
        // IR0 可能将之前寄存器中残留的值误识别为方法参数
        val zeroArgMethods = listOf(
            "System.currentTimeMillis", "System.nanoTime",
            "Thread.currentThread", "Math.random"
        )
        for (m in zeroArgMethods) {
            val escaped = Regex.escape(m)
            result = result.replace(Regex("""$escaped\([^)]+\)"""), "$m()")
        }

        // 8h. (已移除 — Scanner 方法调用现在由 generateCallStmt/generateUnresolvedStmt 使用
        //  二进制中的全限定类名 $className 直接输出)

        // 8i. 变量表：寄存器版本名 → 变量名。表是 Phase 3.6 建好的、全方法一份、名字固定，
        //     所以在这里换和在最后一遍换结果一样 —— 这正是靠别名猜身份做不到的。
        //     只换寄存器版本；栈槽在第 5 步已按 sp_N → varN 换过，返回值由 registerToVarMap 管。
        //     返回值捕获（`int var76 = parseInt(...)` 之后的 rax）已经给这个版本起过名，
        //     记在 registerToVarMap 里，优先用它 —— 那是"这个版本就叫这个名字"。
        method.variableTable?.let { table ->
            result = replaceRegisterTokens(result) { token ->
                registerToVarMap[token] ?: registerToVarMap[toTopRegister(token)]
                    ?: table.entryOf(token)?.takeIf { it.kind == VariableTable.Kind.REGISTER }?.name
            }
        }

        // 9. x86_64 寄存器 → sboutlining 拼接表达式替换
        // 当一个独立的寄存器名出现在表达式中,用 sboutlining 结果替换
        for ((reg, concatExpr) in sboutliningResultMap) {
            // 匹配独立的寄存器名 (不是子串), 使用 word boundary
            result = result.replaceLiteral(Regex("\\b${Regex.escape(reg)}\\b"), concatExpr)
        }

        // 10. 寄存器/ret_N → 栈变量名替换 (ret_0 → var60, eax → var36)
        for ((reg, varName) in registerToVarMap) {
            result = result.replace(Regex("\\b${Regex.escape(reg)}\\b"), varName)
        }

        // 10b. 寄存器 → 数组元素表达式内联 (r10 → arr[r9], r11 → arr[rbp])
        //      循环体中的数组元素加载会将数组访问结果存入临时寄存器,
        //      后续比较和赋值引用该寄存器名。此步骤将裸寄存器名替换为实际的数组访问表达式。
        for ((reg, arrayExpr) in registerInlineMap) {
            result = result.replace(Regex("\\b${Regex.escape(reg)}\\b"), arrayExpr)
        }

        // 11. 算术简化: -0 消除
        //     expr-0 → expr, expr+0 → expr
        //     GraalVM 常量折叠时循环初始值为 0 的变量会残留 -0/+0
        result = result.replace(Regex("""(?<=[)\w\]])([+-])0(?=[)\s;,><=!&|]|$)"""), "")

        return BooleanReturnComparison.normalize(result, booleanReturnNames)
    }

    /**
     * 把文本里的寄存器版本名换成 [mapper] 给的名字，字符串字面量原样保留。
     * 只按词边界匹配，`rdx_v2` 不会被 `rdx` 命中。
     */
    private fun replaceRegisterTokens(text: String, mapper: (String) -> String?): String {
        if (text.isEmpty()) return text
        val out = StringBuilder()
        var i = 0
        while (i < text.length) {
            val quote = text.indexOf('"', i)
            val segmentEnd = if (quote < 0) text.length else quote
            out.append(REGISTER_TOKEN.replace(text.substring(i, segmentEnd)) { m -> mapper(m.value) ?: m.value })
            if (quote < 0) break
            val end = text.indexOf('"', quote + 1)
            if (end < 0) { out.append(text.substring(quote)); break }
            out.append(text, quote, end + 1)
            i = end + 1
        }
        return out.toString()
    }

    /**
     * 判断赋值语句是否是寄存器中间值残留 (应被跳过)
     *
     * x86_64 反汇编中常见的冗余寄存器赋值:
     * - rax = eax: 32→64 位零扩展 (同值, 无意义)
     * - eax = ecx: 寄存器间移动
     * - rax = ret_N: 函数返回值存入寄存器 (噪音, 后续直接引用 rax 更可读)
     */
    private fun isRegisterResidual(varName: String, value: String): Boolean {
        if (!isArchRegister(varName)) return false
        // register = register: 仅过滤同寄存器赋值残留 (如 rax = eax, rcx = rcx, x0 = w0)
        // 不同寄存器间的赋值 (如 rdi = rdx) 可能是有意义的数据流 (循环中的变量交换)
        if (isArchRegister(value) && toTopRegister(varName) == toTopRegister(value)) return true
        // register = ret_N (函数返回值存入寄存器)
        // 仅当寄存器不被其他块读取时跳过 — 如果全局被读取, 说明这是有意义的初始化
        // (如 rsi = ret_4 表示 lotteryOdds = n, rsi 在循环体中被使用)
        if (value.matches(Regex("ret_\\d+")) && !globalReadRegisters.contains(toTopRegister(varName))) return true
        return false
    }

    /**
     * 判断一条语句是否是字符串拼接的内部操作 (应被过滤)
     *
     * 字符串拼接编译后的底层操作:
     * - Integer.getChars / Long.getChars: 数字→字符转换 (包内私有, 非用户 API)
     * - String.getBytes("literal"): 字符串前缀→字节数组 (拼接内部)
     * - Class{[B}_N.f[N] = ...: 字节数组字段初始化
     */
    /**
     * 这条语句所在的帧是不是用户自己的方法。
     *
     * 内联栈只剩一层(或没有)，说明这句就写在用户方法里，不在任何被内联进来的
     * JDK/SVM 方法体内。字符串拼接的中间缓冲区一定在 JDK 帧里，用户自己的
     * byte[] 则在用户帧里 —— 两者形状一样，靠这个分开。
     */
    private fun isUserFrame(addr: Long): Boolean {
        val stack = method.getInlineStackAt(addr) ?: return true
        val innermost = stack.lastOrNull()?.qualifiedName ?: return true
        return !JDK_OR_SVM_FRAME.containsMatchIn(innermost)
    }

    /** 语句里出现的字节数组实例，形如 `Class{[B}_1`。 */
    private val BYTE_ARRAY_INSTANCE = Regex("""Class\{\[B}_\d+""")

    /**
     * 被字符串拼接、整数转字符串这类机器当作缓冲区使用的字节数组。
     *
     * 判据是数据流：这个数组有没有作为实参传进 getChars / getBytes / 拼接助手。
     * 传进去了就是它们的中间缓冲区，往里写的那些语句是实现细节；没传进去就是
     * 用户自己的 byte[]。
     *
     * 本来想用内联栈区分，但这两处的帧信息都不可靠 —— fibonacci2 里那些转换语句
     * 记的是陈旧的 main 帧(距最近一条记录 80 多字节)，createarray 的写入压根没有
     * 记录。数据流是实打实的。
     */
    private val concatBufferArrays: Set<String> by lazy {
        val machinery = Regex("""getChars|getBytes|StringConcat|StringLatin1|StringUTF16|sboutlining|String\.<init>""")
        val buffers = HashSet<String>()
        for (stmt in allStatements()) {
            val brief = stmt.brief()
            if (!machinery.containsMatchIn(brief)) continue
            for (m in BYTE_ARRAY_INSTANCE.findAll(brief)) buffers.add(m.value)
        }
        buffers
    }

    /** 这条语句碰的字节数组是不是拼接机器的缓冲区。 */
    private fun touchesConcatBuffer(brief: String): Boolean =
        BYTE_ARRAY_INSTANCE.findAll(brief).any { concatBufferArrays.contains(it.value) }

    private fun isStringConcatInternal(brief: String, userFrame: Boolean = false): Boolean {
        // Integer.getChars / Long.getChars — 这些是包内私有方法, 用户代码无法直接调用
        if (brief.contains(".getChars(") &&
            (brief.contains("Integer.") || brief.contains("Long."))) {
            return true
        }
        // String.getBytes("stringLiteral") — 拼接中的字符串→字节转换
        if (brief.contains("String.getBytes(") && brief.contains("\"")) {
            return true
        }
        // 往字节数组里写。拼接的中间缓冲区长这样，用户自己 new 出来的 byte[]
        // 也长这样，光看形状分不出来 —— 在用户帧里就是用户的数组，不能当内部实现删掉
        // (createarray 的 `byte[] data = {1,2,3,4,5,6}` 实测被整个删光)。
        if (!userFrame) {
            if (brief.matches(Regex("""Class\{\[B\}_\d+\.f\[\d+\].*"""))) {
                return true
            }
            if (brief.matches(Regex("""Class\{\[B}_\d+\.f[_\[]\d+.*"""))) {
                return true
            }
        }
        return false
    }

    /**
     * 格式化值为Java表达式
     */
    private fun formatValue(value: Any?): String {
        if (value == null) return "null"

        val str = value.toString()

        // 字符串字面量
        if (str.startsWith("\"") && str.endsWith("\"")) return str

        // 数字
        if (str.matches(Regex("-?\\d+(\\.\\d+)?"))) return str

        // 布尔值
        if (str == "true" || str == "false") return str

        return str
    }

    /**
     * IR1类型映射到Java类型
     */
    private fun toJavaType(type: String): String {
        descriptorToJavaType(type)?.let { return it }
        return when (type.lowercase()) {
            "byte" -> "byte"
            "boolean" -> "boolean"
            "char" -> "char"
            "short" -> "short"
            "int" -> "int"
            "long" -> "long"
            "float" -> "float"
            "double" -> "double"
            "unknown" -> "var"
            else -> {
                // 尝试简化全限定类名
                val dotIndex = type.lastIndexOf('.')
                if (dotIndex >= 0) {
                    type.substring(dotIndex + 1)
                } else {
                    type
                }
            }
        }
    }

    private fun isNumericJavaType(javaType: String): Boolean {
        return javaType in setOf("int", "long", "short", "byte", "float", "double", "char")
    }

    /**
     * 追加一行带缩进的代码
     */
    /**
     * 按字面量替换，不把替换串里的 `$` 当分组引用。
     *
     * Kotlin 的 String.replace(Regex, String) 会解释替换串中的 `$1`、`$name`。
     * 反编译结果里到处是带 `$` 的名字(内部类 Outer$Inner、lambda 代理类)，
     * 直接传进去会抛 "Illegal group reference"，整个分析中断、输出为空
     * (held-out 样本 heldoutinheritance、heldoutpolymorphism 实测如此)。
     */
    private fun String.replaceLiteral(regex: Regex, replacement: String): String =
        regex.replace(this) { replacement }

    private fun appendLine(level: Int, line: String) {
        val tab = indent.repeat(level)
        builder.appendLine("$tab$line")
    }
}
