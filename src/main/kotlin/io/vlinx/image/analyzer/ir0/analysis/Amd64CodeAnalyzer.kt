package io.vlinx.image.analyzer.ir0.analysis

import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.AppOptions
import io.vlinx.image.analyzer.ExceptionHandlerDecoder
import io.vlinx.image.analyzer.ExceptionRegionAnalyzer
import io.vlinx.image.analyzer.ir0.variable.Parameter
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.*
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceFieldInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.UnresolvedInstanceInfo
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.data.*
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.comm.Caches
import io.vlinx.image.analyzer.ir0.insn.*
import io.vlinx.image.analyzer.ir0.operand.*
import io.vlinx.image.analyzer.util.ExceptionUtils
import io.vlinx.image.analyzer.util.InsnUtils
import io.vlinx.image.analyzer.util.LEByteUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.InsnWriteEffects
import io.vlinx.logging.Logger
import kotlin.collections.ArrayList


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-15
 * @version 1.0.0
 */

class Amd64CodeAnalyzer(override val options: AnalysisOptions, val method: Method) : ICodeAnalyzer {

    private val continueRoutes = HashMap<Route, Int>()
    private val latchRoutes = HashMap<Route, Int>()
    // Node-level visit counters as backstop against infinite recursion when route-based rate-limiting fails
    private val latchNodeVisits = HashMap<Long, Int>()
    private val continueNodeVisits = HashMap<Long, Int>()
    private val MAX_NODE_VISITS = 6
    private val MAX_RECURSION_DEPTH = 200
    private val MAX_ROUTES = 200
    // Total node-visits budget across the entire goThrough traversal; caps exponential path explosion
    private val MAX_GOTO_TOTAL_VISITS = 100_000
    private var goThroughTotalVisits = 0

    companion object {

        // 所有的比较方向为:　target compare source, intel汇编中target在左，source在右

        val JCC_EQUAL = arrayOf("je", "jz")

        // 不等(不为0)
        val JCC_NOT_EQUAL = arrayOf("jne", "jnz")

        // 小于跳转，jl有符号数, jb无符号数，不大于等于
        val JCC_LESS = arrayOf("jl", "jb", "jnge", "jnae")

        // 小于等于，不大于
        val JCC_LESS_EQUAL = arrayOf("jle", "jbe", "jng", "jna")

        // 大于, jg有符号数，ja无符号数，不小于等于
        val JCC_GREAT = arrayOf("jg", "ja", "jnle", "jnbe")

        // 大于等于，不小于
        val JCC_GREAT_EQUAL = arrayOf("jge", "jae", "jnl", "jnb")

        val JCC_NORMAL_CONDITIONS = arrayOf(
            *JCC_EQUAL,
            *JCC_NOT_EQUAL,
            *JCC_LESS,
            *JCC_LESS_EQUAL,
            *JCC_GREAT,
            *JCC_GREAT_EQUAL
        )

        val JCC_MNEMONICS = arrayOf(
            "ja",
            "jae",
            "jb",
            "jbe",
            "jc",
            "jcxz",
            "je",
            "jecxz",
            "jg",
            "jge",
            "jl",
            "jle",
            "jna",
            "jnae",
            "jnb",
            "jnbe",
            "jnc",
            "jne",
            "jng",
            "jnge",
            "jnl",
            "jnle",
            "jno",
            "jnp",
            "jns",
            "jnz",
            "jo",
            "jp",
            "jpe",
            "jpo",
            "js",
            "jz",
        )

        val JMP_MNEMONICS = arrayOf(
            *JCC_MNEMONICS,
            "jmp"
        )

        val DATA_REGISTERS = listOf(
            "rax",
            "rbx",
            "rcx",
            "rdx",
            "rdi",
            "rsi",
            "eax",
            "ebx",
            "ecx",
            "edx",
            "edi",
            "esi",
            "ax",
            "bx",
            "cx",
            "dx",
            "di",
            "si",
            "al",
            "bl",
            "cl",
            "dl",
            "ah",
            "bh",
            "ch",
            "dh",
            "sil",
            "dil",
            "r8",
            "r9",
            "r10",
            "r11",
            "r12",
            "r13",
            "r8d",
            "r9d",
            "r10d",
            "r11d",
            "r12d",
            "r13d",
            "r14d",
            "r15d",
            "r8w",
            "r9w",
            "r10w",
            "r11w",
            "r12w",
            "r13w",
            "r14w",
            "r15w",
            "r8b",
            "r9b",
            "r10b",
            "r11b",
            "r12b",
            "r13b",
            "r14b",
            "r15b",
            "xmm0",
            "xmm1",
            "xmm2",
            "xmm3",
            "xmm4",
            "xmm5",
            "xmm6",
            "xmm7",
            "xmm8",
            "xmm9",
            "xmm10",
            "xmm11",
            "xmm12",
            "xmm13",
            "xmm14",
            "xmm15",
            //NativeImage中BP也当作数据寄存器，不作为栈基（底）寄存器使用
            "rbp",
            "ebp",
            "bp",
            "bpl"
        )

        val FLOAT_REGISTERS = listOf(
            "xmm0",
            "xmm1",
            "xmm2",
            "xmm3",
            "xmm4",
            "xmm5",
            "xmm6",
            "xmm7",
            "xmm8",
            "xmm9",
            "xmm10",
            "xmm11",
            "xmm12",
            "xmm13",
            "xmm14",
            "xmm15",
            // AVX 的 256 位寄存器。VEX 编码的向量搬运会写 ymm 形式,
            // 例如 vmovdqu ymmword ptr [rax + 4], ymm0
            "ymm0",
            "ymm1",
            "ymm2",
            "ymm3",
            "ymm4",
            "ymm5",
            "ymm6",
            "ymm7",
            "ymm8",
            "ymm9",
            "ymm10",
            "ymm11",
            "ymm12",
            "ymm13",
            "ymm14",
            "ymm15",
        )

        val FLOAT_COMMANDS = listOf(
            "movss", "movsd", "movaps", "movapd", "movdqu", "movdqa",
            // VEX(AVX) 编码的同名指令, 语义与上面一一对应
            "vmovss", "vmovsd", "vmovaps", "vmovapd", "vmovups", "vmovupd",
            "vmovdqu", "vmovdqa"
        )

        /**
         * VEX(AVX) 编码的搬运指令。
         *
         * 它们就是 SSE 同名指令加个 v 前缀, 语义相同, 区别只在多了一个不破坏源操作数的
         * 三操作数形式。此前所有样本都是在 Rosetta 模拟的 x86_64 上编的, 那里不暴露 AVX,
         * 所以一条都没出现过；真实的现代 CPU 上编出来的二进制满篇都是。
         */
        /** 浮点比较指令，SSE 与 VEX(AVX) 两种编码，语义相同。 */
        val FLOAT_CMP_COMMANDS = listOf("ucomisd", "ucomiss", "vucomisd", "vucomiss")

        /** 会设置标志位、可以给后面的条件跳转当依据的指令。 */
        val FLAG_SETTING_COMMANDS = listOf("test", "cmp", "lock cmpxchg") + FLOAT_CMP_COMMANDS

        private val GENERAL_REGISTER_TOKEN = Regex("(?<![A-Za-z0-9_])(r[abcd]x|r[sd]i|rbp|r(?:[89]|1[0-5])|e[abcd]x|e[sd]i|ebp|r(?:[89]|1[0-5])d)(?![A-Za-z0-9_])")
        private val CONDITION_CODES = listOf("e", "z", "ne", "nz", "l", "nge", "le", "ng", "g", "nle", "ge", "nl",
            "b", "c", "nae", "be", "na", "a", "nbe", "ae", "nb", "nc", "s", "ns")
        val FLAG_SELECT_COMMANDS = CONDITION_CODES.map { "set$it" } + CONDITION_CODES.map { "cmov$it" }.filter { it != "cmovl" }
        val VEX_MOV_COMMANDS = listOf(
            "vmovss", "vmovsd", "vmovd", "vmovq",
            "vmovaps", "vmovapd", "vmovups", "vmovupd",
            "vmovdqa", "vmovdqu"
        )

        // 用于指示对象在heap中的bias
        val BIAS_REGISTER = "r14"
        val TLAB_REGISGER = "r15"
        val STACK_REGISTER = "rsp"
        val IP_REGISTER = "rip"
        val RET_REGISTER = "rax"
    }

    override val dataRegisters = DATA_REGISTERS

    override val floatRegisters = FLOAT_REGISTERS

    override val floatCommands: List<String> = FLOAT_COMMANDS


    // 按照参数传递的顺序排列寄存器，未考虑浮点数参数与超过6个参数的操作
    override val paramRegisters = mutableListOf(
        "rdi", "rsi", "rdx", "rcx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"
    )

    override val specialRegisters = mutableListOf(STACK_REGISTER, IP_REGISTER)


    override val biasRegister = BIAS_REGISTER
    override val tlabRegister = TLAB_REGISGER
    override val stackRegister: String = STACK_REGISTER
    override val ipRegister: String = IP_REGISTER
    override val retRegister: String = RET_REGISTER

    override var regParamsSize: Int = 6
    override var regFloatParamsSize: Int = 8

    private val nodes = LinkedHashSet<BlockNode>()

    fun preAnalyƒze() {

    }

    fun analyze0() {

    }

    override fun analyze() {
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeLibraryLoad.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeIntegerBoxing.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeDecimalPrintRegion.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeArraySizeGuards.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeParsingArrayGuard.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeOptionalArrayInput.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeThreadSleep.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeReflectiveAccess.prepare(method)
        if (options.parseMethodInvoke) {
            io.vlinx.image.analyzer.ir1.analysis.NativeDefaultLocaleConstruction.prepare(method)
            io.vlinx.image.analyzer.ir1.analysis.NativeArrayCopyApi.prepare(method)
        }
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeConstructedLiteral.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeStringEquals.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeStringPairEquals.prepare(method)
        if (options.parseMethodInvoke) io.vlinx.image.analyzer.ir1.analysis.NativeCaseInsensitiveEquals.prepare(method)
        method.restoreConditionalValues = repeatedStringValue() || conditionalValues?.controlsBranch() == true || conditionalValues?.needsScalarMerges() == true
        createCFG()

        if (!options.parseMethodInvoke) {
            return
        }

        // 异常处理区域来自 SVM 元数据，不依赖 CFG，因此可以在这里就构建出来，
        // 供下面按 catch 代码体入口切分基本块使用
        buildExceptionRegionMap()
        splitBlocksAtExceptionHandlerBodies()

        // 控制流分析最重要一步，消除block之间的指令重叠，形成的结构才是程序原初的结构
        reArrageBlocks()
        repairNativeIntegerComparisons()
        materializeConditionalJoins()

        optimizeBlocks()
        optimizeBlocks()

        unifyCallArities()

        findTerminalNode()
        // optional
        method.removeUnconnectedNodes()

        if (options.cfgFilePath.isNotBlank()) {
            method.exportCFG(options.cfgFilePath)
        }

        findLoop()

        // 循环体中的寄存器值来自上一次迭代，不应使用循环前的常量值
        // 在循环检测之后、控制流結構化之前，对循环体block重新分析，用符号化的寄存器引用替换常量传播的值
        reprocessLoopBodies()
        if (nativeArrayLoadLocals.isNotEmpty()) reprocessLoopBodies()
        // Use the corroborated public ABI after replay too: x86 MOV32 leaves
        // zero-extended bits, whereas a Java int argument is signed.
        for (node in method.getBlockNodes()) for (call in node.value.insns.filterIsInstance<CallInsn>()) {
            val signature = io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile,call.target) ?: continue
            for ((parameter, value) in call.paramMap) {
                if (signature.arguments[parameter.location.toString()] != "int") continue
                NativeValueFlow.number(value.toString())?.let { call.paramMap[parameter] = it.toInt() }
            }
        }

        if (options.processIfAndWhile) {
            val graphNodes = method.getCFGNodes()
            if (method.restoreConditionalValues) {
                method.originalIfEdges = graphNodes.mapNotNull { n ->
                    val cond = method.condSuccessor(n)
                    val direct = method.directSuccessor(n)
                    if (n.value.lastInsn() is IfInsn && cond != null && direct != null)
                        n.value.addr to (cond.value.addr to direct.value.addr) else null
                }.toMap()
                method.normalPostdominators = io.vlinx.image.analyzer.ir1.analysis.NormalPostdominators(
                    graphNodes.associate { n -> n.value.addr to method.successors(n).map { it.value.addr }.toSet() },
                    graphNodes.filter { n -> n.value.insns.any { it is RetInsn } }.map { it.value.addr }.toSet())
            }
            processWhile()
            processIf()
            // Remove unreachable blocks after CFG restructuring
            method.removeUnconnectedNodes()
            createRoute()
        }


        // 一个block可以从多个block进入，每个进入的block都会带一个inputVarMap, 有差异的寄存器变量，不能在下面的步骤中展开
        calcDiffVars()
        // 寄存器在程序源代码中是不存在的，寄存器是在程序编译之后用于中间赋值使用，所以对于寄存器的值，在代码中要尽量允许展开
        extractRegisterAssigns()
        eliminateRedundantAssigns()
        eliminateRedundantAssigns()

        for ((at, local) in nativeArrayLoadLocals) {
            val (block, value) = nativeArrayLoadValues[at] ?: continue
            val insert = block.insns.indexOfFirst { it.addr >= at }.let { if (it < 0) block.insns.size else it }
            block.insns.add(insert, AssignInsn(at, local, value, false, null))
        }
        // 构建内联方法调用栈映射 (通用内联方法识别)
        buildInlineStackMap()
    }

    /**
     * 让异常处理器的 catch 代码体入口成为独立的基本块。
     *
     * CFG 构建只跟随普通控制流，不认异常表里"这段代码抛异常时跳到哪儿"那条边，
     * 所以 catch 代码体的入口地址常常落在某个基本块的中间。
     * 例如 catch 体入口紧跟在"调用运行时函数创建异常对象"之后，
     * 两者被划进同一个块，后续就没办法把 catch 体当成一个结构单元来生成。
     *
     * 这里按 [ExceptionHandlerDecoder] 解出来的入口地址把所在块切开。
     * 切分产生的指令重叠交由随后的 [reArrageBlocks] 统一消除。
     */
    private fun splitBlocksAtExceptionHandlerBodies() {
        if (method.exceptionRegions.isEmpty()) return

        val bodyAddrs = linkedSetOf<Long>()
        val caughtTypeByBody = HashMap<Long, String>()
        val decodedHandlers = HashSet<Long>()
        for (region in method.exceptionRegions) {
            if (!decodedHandlers.add(region.handlerAddr)) continue
            val decoded = ExceptionHandlerDecoder.decode(method, region.handlerAddr) ?: continue
            decoded.clauses.forEach { clause ->
                bodyAddrs.add(clause.bodyAddr)
                clause.exceptionType?.let { caughtTypeByBody.putIfAbsent(clause.bodyAddr, it) }
            }
        }
        if (bodyAddrs.isEmpty()) return

        for (bodyAddr in bodyAddrs) {
            // 已经是某个块的起点，不需要再切
            if (method.getBlockNode(bodyAddr) != null) continue
            val bodyIndex = method.getIndexOfAsmInsn(bodyAddr)
            if (bodyIndex < 0) continue

            val owner = findBlockNodeContaining(bodyAddr)
            if (owner != null) {
                Logger.DEBUG(
                    "Splitting ${owner.value.blockName()} at catch body 0x${bodyAddr.toString(16)}"
                )
                enterNewBlock(owner, bodyIndex)
                continue
            }

            // 这段代码只能经异常边到达，普通控制流分析没有为它建过块。
            // 单独建一个块并就地分析，但不往主 CFG 连边 —— 连边会改变块的前驱关系
            // 与遍历顺序，实测会让原本能生成 try/catch 的方法反而生成不出来。
            // 代码生成阶段会单独补上这些块。
            Logger.DEBUG("Building isolated block for catch body 0x${bodyAddr.toString(16)}")
            val isolated = BlockNode(Block(method, bodyAddr))
            method.addBlockNode(bodyAddr, isolated)
            // addBlockNode 只登记地址，不进控制流图(只有 root 会进)。
            // 不进图就没有后继边，任何按图遍历的阶段都看不见这个块和它后面的代码。
            method.addCFGNode(isolated)
            isolated.value.asmIndex = bodyIndex
            seedCaughtExceptionObject(isolated, caughtTypeByBody[bodyAddr])
            analyzeAsmInsns(isolated, true)
            method.isolatedCatchBodyNodes.add(isolated)
        }
    }

    /**
     * 在 catch 代码体入口把异常对象放进返回值寄存器。
     *
     * 运行时是这样进入处理器的(ExceptionUnwind.jumpToHandler)：
     * `KnownIntrinsics.farReturn(exception, sp, handlerIP, ...)` —— 异常对象作为
     * farReturn 的返回值传过去，也就是留在**返回值寄存器**里(x86_64 上是 rax)。
     *
     * 这个块没有前驱，数据流没法从别处推出 rax 里装的是什么，
     * 于是 `oob.getMessage()` 在 IR 里只剩 `unresolved@[[rax, +, 8]]`,
     * 拼接还原认不出它，catch 体里那句 println 就丢了半截
     * (heldoutbounds 实测只还原出 "index rejected: ")。
     * 这里按调用约定把它补上，类型取异常表里记的捕获类型。
     */
    private fun seedCaughtExceptionObject(node: BlockNode, caughtType: String?) {
        if (caughtType.isNullOrBlank()) return
        val block = node.value
        // x86_64 的返回值寄存器是 rax
        block.setContainerValue(Register("rax", block), InstanceInfo(0, 0, caughtType))
    }

    /**
     * 同一个被调方法在各调用点的实参个数对齐。
     *
     * 一个方法只有一个签名。callee 分析识别不出参数时，各调用点退回"看调用方参数寄存器
     * 里有什么"的猜测，而寄存器里常有上一步的残留(TLAB 分配留下的大小、数组引用)，
     * 猜出来的个数就因调用点而异 —— stringarray 里同一个 Integer.toString,
     * 一处猜成 3 个、一处猜成 1 个。
     *
     * 取最小值: 调用方猜测只会把残留多算进去，不会把真正的实参漏掉
     * (实参寄存器在调用时必定有值)。
     */
    private fun unifyCallArities() {
        val sites = HashMap<Long, MutableList<CallInsn>>()
        for (node in method.getCFGNodes()) {
            for (insn in node.value.insns) {
                if (insn is CallInsn && insn.target > 0) sites.getOrPut(insn.target) { ArrayList() }.add(insn)
            }
        }
        for ((target, calls) in sites) {
            if (calls.size < 2) continue
            // callee 分析成功的，各点本来就一致，不碰
            if (!Caches.calleeParams[target].isNullOrEmpty()) continue
            // 一个实参都没猜出来的调用点，说明那里的寄存器状态是未知的，不是"没有参数"。
            // 让它参与取最小会把所有调用点的实参都清空(stringarray 实测: 循环体被复制出的
            // 调用点猜出 0 个，把 Integer.toString(rcx) 也拉成了 toString())。
            val known = calls.filter { it.paramMap.isNotEmpty() }
            if (known.size < 2) continue
            val arity = known.minOf { it.paramMap.size }
            for (call in known) {
                while (call.paramMap.size > arity) call.paramMap.remove(call.paramMap.keys.last())
            }
        }
    }

    /** 找出指令地址 [addr] 落在其内部（而非起点）的基本块。 */
    private fun findBlockNodeContaining(addr: Long): BlockNode? {
        return method.getBlockNodes().firstOrNull { node ->
            node.value.addr != addr && node.value.insns.any { it.addr == addr }
        }
    }

    /**
     * 从 SVM 元数据构建内联方法调用栈映射。
     *
     * 查询 frameInfoEncodings 中的所有 IP 条目，提取方法地址范围内
     * 所有内联上下文（包含非内联边界标记），填充到 method.inlineStacks 中。
     * 这些数据将被 JavaCodeGenerator 用于通用内联方法折叠。
     */
    private fun buildInlineStackMap() {
        try {
            val mapping = method.binaryFile.svmMapping()
            // 使用 getAllInlineContextsForRange 获取完整的上下文映射（含非内联边界标记）
            val stacks = mapping.getAllInlineContextsForRange(method.startAddr, method.endAddr)
            if (stacks.isNotEmpty()) {
                method.inlineStacks.putAll(stacks)
                val inlinedCount = stacks.values.count { it.size > 1 }
                Logger.DEBUG("Built inline context map for ${method.name}: ${stacks.size} IPs total, $inlinedCount with inlined methods")
            }
        } catch (e: Exception) {
            Logger.DEBUG("Failed to build inline stack map: ${e.message}")
        }
    }

    /**
     * 从 SVM 元数据构建异常处理区域映射。
     * 查询 codeInfoEncodings 中方法范围内的 IP 条目，
     * 将有 exceptionOffset 的 IP 合并为异常区域，填充到 method.exceptionRegions 中。
     */
    private fun buildExceptionRegionMap() {
        try {
            val mapping = method.binaryFile.svmMapping()
            val exIPEntries = mapping.exceptionIPEntriesInRange(method.startAddr, method.endAddr)
            val regions = ExceptionRegionAnalyzer.extractRegions(
                exIPEntries, method.startAddr, method.endAddr
            )
            if (regions.isNotEmpty()) {
                method.exceptionRegions.addAll(regions)
                Logger.DEBUG("Found ${regions.size} exception regions for ${method.name}")
            }
        } catch (e: Exception) {
            Logger.DEBUG("Failed to build exception region map: ${e.message}")
        }
    }

    private fun findTerminalNode() {
        val dfs = method.depthFirstPreOrder(method.root)
        for (child in dfs) {
            for (insn in child.value.insns) {
                if (insn is RetInsn) {
                    child.value.terminal = true
                    break
                }
            }
        }
    }

    private fun processWhile() {
        method.getCFGNodes().filter { it.loopHeader }.forEach { header ->
            WhileBlockNode(method, header)
        }
    }

    private fun processIf() {

        val dfs = method.depthFirstPreOrder(method.root)
        val route = ArrayList<BlockNode>()
        dfs.forEach {
            route.add(it)
        }

        route.forEach {
            if (it is IfBlockNode) {
                return@forEach
            }

            if (it is WhileBlockNode) {
                it.processIf()
                return@forEach
            }

            if (it.value.lastInsn() is IfInsn) {
                IfBlockNode(method, it)
            }
        }

    }


    private fun reArrageBlocks() {
        val values = method.getBlockNodes(true)
        val size = values.size

        // 从后往前找
        for (i in size - 2 downTo 0) {
            val currentNode = values.elementAt(i)
            val nextNode = values.elementAt(i + 1)

            val startAddr = currentNode.value.addr
            val endAddr = currentNode.value.lastInsn()?.addr ?: continue

            // 说明nextNode插入到了currentNode的中间
            if (nextNode.value.addr in (startAddr + 1)..endAddr) {
                currentNode.value.insns.removeIf { it.addr >= nextNode.value.addr }
                val set = LinkedHashSet<BlockNode>()
                set.addAll(method.successors(currentNode))
                set.forEach {
                    method.removeEdge(currentNode, it)
                }
                method.putEdge(currentNode, nextNode)
            }
        }
    }


    private fun optimizeBlocks() {
        optimizeBlocks(method.root, HashSet())
    }

    private fun optimizeBlocks(currentNode: BlockNode, visited: HashSet<BlockNode>) {
        if (visited.contains(currentNode)) {
            return
        }

        visited.add(currentNode)

        val set = LinkedHashSet<BlockNode>()
        set.addAll(method.successors(currentNode))

        // 移除没有后继，同时指令内容也为空的block，为了达到彻底的移除效果，optimizeBlocks需要做两遍
        if (set.isEmpty()) {
            if (currentNode.value.insns.none { !it.removable } &&
                currentNode.value.insns.none { it.addr in nativeArrayRegisterFlow?.terminatingCalls.orEmpty() }) {
                method.removeCFGNode(currentNode)
                return
            }
        }

        set.forEach {
            // 这里的removable通过查询方法名称的时候设置，如果包含可以移除的方法名称，则将这个block设置为removable
            if (it.value.removable) {
                method.removeEdge(currentNode, it)
                // 移除后对if语句做出处理
                if (currentNode.value.lastInsn() is IfInsn) {
                    val ifInsn = currentNode.value.lastInsn() as IfInsn
                    if (ifInsn.target == it.value.addr) {
                        ifInsn.removable = true
                    }
                }
            }
        }


        if (currentNode.value.lastInsn() is IfInsn) {
            val ifInsn = currentNode.value.lastInsn() as IfInsn
            if (ifInsn.removable) {
                method.condSuccessor(currentNode)?.let { method.removeEdge(currentNode, it) }
            }


            confusedStatusCheck(ifInsn, currentNode)
        }


        set.forEach {
            optimizeBlocks(it, visited)
        }
    }

    private fun confusedStatusCheck(ifInsn: IfInsn, currentNode: BlockNode): Boolean {
        /*
        下面这种情况予以移除
        0x1235	if (rdx == 2) <0x122e test rdx, 2, goto 0x18f4, removable=false>
        {
              loc_0x18f4:
              0x18f4	r8 = r9 <0x18f4 mov r8, r9, removable=false>
              0x18fe	if (rdx == 1) <0x18f7 test rdx, 1, goto 0x1931, removable=false>
              {
                  loc_0x1931:
                  0x1931	p@[r8-8] = 0 <0x1931 mov byte ptr [r8 - 8], 0, removable=false>
                  0x1936	jmp 0x123b
         */

        if (ifInsn.cmpInsn != null
            && ifInsn.cmpInsn!!.opcode == "test"
            && (dataRegisters.contains(ifInsn.cmpInsn!!.leftStmt.toString()))
        ) {
            if (ifInsn.cmpInsn!!.rightStmt.toString() == "2") {
                val targetBlock = method.getBlockNode(ifInsn.target)?.value ?: return false
                if (targetBlock.insns.size != 2) {
                    return false
                }

                if (targetBlock.lastInsn() is IfInsn) {
                    val lastIf = targetBlock.lastInsn() as IfInsn
                    val cmp = lastIf.cmpInsn ?: return false
                    if (cmp.opcode == "test" && dataRegisters.contains(cmp.leftStmt.toString()) && cmp.rightStmt.toString() == "1") {
                        method.removeEdge(currentNode, method.getBlockNode(ifInsn.target)!!)
                        ifInsn.removable = true
                        return true
                    }
                }
            }
        }

        return false

    }

    private fun jccToIf(block: Block, jccInsn: JccInsn, cmpInsn: CmpInsn) {

        var symbol = ""

        var leftStmt: Any? = cmpInsn.leftStmt
        var leftValue = cmpInsn.leftValue
        var rightStmt: Any? = cmpInsn.rightStmt
        var rightValue = cmpInsn.rightValue

        symbol =
            if (JCC_EQUAL.contains(jccInsn.opcode)) {
                "=="
            } else if (JCC_NOT_EQUAL.contains(jccInsn.opcode)) {
                "!="
            } else if (JCC_GREAT.contains(jccInsn.opcode)) {
                ">"
            } else if (JCC_GREAT_EQUAL.contains(jccInsn.opcode)) {
                ">="
            } else if (JCC_LESS.contains(jccInsn.opcode)) {
                "<"
            } else if (JCC_LESS_EQUAL.contains(jccInsn.opcode)) {
                "<="
            } else {
                ""
            }


        // TODO test 需要更好的处理， 0x16f2 <0x16eb test rdx, 1, goto 0x174c, removable=false> <0x152a test rdx, 2, goto 0x171a, removable=false>
        if (cmpInsn.opcode == "test") {
            leftStmt = Expression(leftStmt, "&", rightStmt)
            rightStmt = 0
        }

        if (symbol.isEmpty()) {
            throw Exception("Invalid jcc insn")
        }

        val ifInsn = IfInsn(
            jccInsn.addr,
            leftStmt,
            rightStmt,
            leftValue,
            rightValue,
            jccInsn.target,
            symbol,
            cmpInsn
        )

        // 移除jcc
        block.removeLastInsn()
        // 移除cmp
        block.removeLastInsn()
        block.addInsn(ifInsn)

    }

    private fun shouldSkip(insn: CsInsn, prevInsn: CsInsn?, block: Block): Boolean {

        val skipRegisters = listOf<String>(this.stackRegister, this.biasRegister, this.tlabRegister)

        if (insn.mnemonic == "prefetchnta" || insn.mnemonic == "nop" || insn.mnemonic == "int3") {
            return true
        }

        val ops = insn.opStr.split(',').map { it.trim() }.toList()

        // 跟rsp有关的sub与add都可以跳过
        if (insn.mnemonic == "sub" || insn.mnemonic == "add") {
            if (ops[0] == this.stackRegister) {
                return true
            }
        } else if (insn.mnemonic == "lea") {
            val operands = getOperands(insn, block)
            if (operands.size == 2) {
                if (operands[0].opStr.contains("rbx") && operands[1].opStr.contains("rsp")) {
                    return true
                }
            }
        } else if (JCC_MNEMONICS.contains(insn.mnemonic) && prevInsn != null) {
            // 跟TLAB_REGISTER(r15)有关的判断与跳转都可以跳过
            if (prevInsn.opStr.contains(this.tlabRegister)) {
                return true
            }
        } else if (insn.mnemonic == "mov") {
            // 这种固定的形式可以跳过
            if (ops[0] == "qword ptr [r15 + 0x28]") {
                return true
            }
            // 单独给rsp赋值可以跳过
            else if (ops[0] == "rsp") {
                return true
            }
        } else if (insn.mnemonic == "cmp") {
            // 与TLAB_REGISTER(r15)有关的cmp可以跳过
            // 包括直接形式: cmp rbx, r15
            // 以及间接形式: cmp qword ptr [r15 + 0x18], rsi 等
            if (insn.opStr.contains(this.tlabRegister)) {
                return true
            }
        }


        // 单独对skipRegisters的操作,skip
        // 单独出现r14, r15, rsp，全部skip
        if (ops.isNotEmpty()) {
            if (skipRegisters.contains(ops[0])
            ) {
                return true
            }

            if (ops.size > 1) {
                if (skipRegisters.contains(ops[1])) {
                    return true
                }
            }
        }

        return false
    }

    private fun createCFG() {
        val addr = method.getAsmInsnByIndex(0)!!.address
        val root = BlockNode(Block(method, addr))
        method.root = root
        if (root.value.method.javaMain) {
            val instanceInfo = InstanceInfo(0, 0, "[Ljava/lang/String;")
            // TODO 根据不同操作系统，传入不同寄存器
            root.value.setContainerValue(Register("rdi", root.value), instanceInfo)
        }
        method.entryParameterTypes.entries.forEachIndexed { index, (register, type) ->
            val parameter = io.vlinx.image.analyzer.ir0.variable.Parameter(root.value.parseOperand(register), root.value)
            parameter.type = type
            method.addParameter(parameter)
            val stack = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.stack(register)
            root.value.setContainerValueByName(if (stack == null) register else "sp_${stack.offset}", "arg$index")
        }
        method.entryScalarValues.forEach { (register, value) -> root.value.setContainerValueByName(register, value) }
        createCFG(root, 0)
    }

    private fun createCFG(blockNode: BlockNode, startIndex: Int) {
        // 避免形成环，已经分析过的节点不再分析
        if (method.getBlockNode(blockNode.value.addr) != null) {
            return
        }

        val block = blockNode.value
        block.asmIndex = startIndex
        method.addBlockNode(block.addr, blockNode)
        analyzeAsmInsns(blockNode, true)
    }

    /**
     * [header] 是不是支配 [node]：把 header 从图里挖掉之后，从根还能不能走到 node。
     *
     * 判回边不能只看"这个节点在当前深度优先路径上"。编译器会把冷分支排到方法末尾，
     * 两条分支的汇合点就要靠一条向后跳转到达；那条边看着像回边，其实是普通的汇合
     * (fibonacci2 里 `if (i<0)` 的两支汇合在一条对齐 NOP 上，实测被当成了循环头,
     * 循环体从汇合点起被整段截断)。
     *
     * 回边的定义是 v 支配 u：从根到 u 的每条路径都必经 v。汇合点不满足这条。
     */
    /** SVM 里抛异常的辅助方法，调用之后不会回到下一条指令。 */
    private fun neverReturns(insn: io.vlinx.image.analyzer.ir0.insn.IR0Insn?): Boolean {
        val call = insn as? CallInsn ?: return false
        val name = call.targetMethodName
        return name.contains("ImplicitExceptions.throw") || Regex("""\.throwNew\w*Exception""").containsMatchIn(name)
    }

    private fun dominates(header: BlockNode, node: BlockNode): Boolean {
        if (header == node) return true
        if (method.root == header) return true
        val seen = HashSet<BlockNode>()
        val stack = ArrayList<BlockNode>()
        stack.add(method.root)
        seen.add(method.root)
        while (stack.isNotEmpty()) {
            val current = stack.removeAt(stack.size - 1)
            if (current == node) return false
            for (successor in method.successors(current)) {
                if (successor == header) continue
                if (seen.add(successor)) stack.add(successor)
            }
        }
        return true
    }

    private fun findLoop() {
        val route = ArrayList<BlockNode>()
        val visited = HashSet<BlockNode>()
        route.add(method.root)
        visited.add(method.root)
        // TODO 更好的遍历和记录方式
        nodes.add(method.root)
        method.successors(method.root).forEach {
            findLoop(method.root, it, route, visited)
        }
        route.remove(method.root)
    }

    // TODO 移除掉这个visited
    private fun findLoop(
        inputNode: BlockNode,
        currentNode: BlockNode,
        route: ArrayList<BlockNode>,
        visited: HashSet<BlockNode>,
    ) {

        currentNode.inputs.add(inputNode)

//        if (currentNode.inputs.size >= 2) {
//            currentNode.value.findDiffVars(currentNode.inputs.first().value, inputNode.value, currentNode)
//        }

        // 路径中包含当前节点，说明存在环，不再地继续往下遍历，记录相关环信息
        if (route.contains(currentNode)) {
            // 在路径上只是必要条件，还得 currentNode 支配 inputNode 才是回边
            if (!dominates(currentNode, inputNode)) return
            currentNode.loopHeader = true
            val idx = route.lastIndexOf(currentNode)
            val loopRoute = ArrayList<BlockNode>()
            loopRoute.addAll(route.subList(idx, route.size))
            currentNode.loopRoutes[inputNode!!] = loopRoute
            return
        }

        // 已完全探索过的节点不需要再递归（只需记录 inputs）
        if (!visited.add(currentNode)) {
            return
        }

        // TODO 更好的遍历和记录方式
        nodes.add(currentNode)
        route.add(currentNode)

        val set = LinkedHashSet<BlockNode>()
        set.addAll(method.successors(currentNode))

        for (child in set) {
            findLoop(currentNode, child, route, visited)
        }


        route.remove(currentNode)
    }

    /**
     * 循环体中的寄存器值来自上一次迭代（或循环前的初始值），在数据流分析中不能使用循环前的常量值。
     * 此方法在findLoop之后调用，对每个循环体block清除寄存器的containerValues，
     * 然后重新分析指令，使得算术运算和赋值操作保留符号化的寄存器引用（如 edi+edx）而不是常量（如 1+1）。
     */
    private fun reprocessLoopBodies() {
        for (node in nodes) {
            if (!node.loopHeader) continue

            // 收集循环体中所有可达的 CFG 节点 (不仅仅是直接路由上的节点)
            // 这样才能处理循环体内嵌套的 if-else 分支中的所有 block
            val allLoopBodyNodes = collectAllLoopBodyNodes(node)

            // 先收集所有循环体中被赋值的寄存器和栈变量 (全局循环变量集合)
            // 不仅是寄存器(Register)，也包括栈变量(Variable, sp_XX)，
            // 因为循环变量可能通过栈来传递（如 sp_96 = secondTerm）
            val allLoopVariantRegs = HashSet<String>()
            for (bodyNode in allLoopBodyNodes) {
                for (insn in bodyNode.value.insns) {
                    if (insn is AssignInsn && (insn.variable is Register || insn.variable is Variable)) {
                        allLoopVariantRegs.add(insn.variable.toString())
                    }
                }
            }

            // 对每个循环体 block 进行重分析 (使用全局寄存器集合)
            for (bodyNode in allLoopBodyNodes) {
                // 循环头也重分析: 它的入口值第一轮来自循环前、以后各轮来自回边, 跟别的体块一样。
                // Graal 旋转过的循环体就在头块里(fibonacci: `edi+ebx` 被折成 `1+1`)。
                // 头块只有条件时, 清掉的寄存器在条件里本来就以符号名出现, 重分析不改变结果。
                reprocessLoopBodyBlock(bodyNode, allLoopVariantRegs)
            }

            // 跨block数据流传播：对于仍然未解析的寄存器引用 (如 "r10"、"rsi")，
            // 尝试从同一循环体内其他block的containerValues中获取其值
            resolveUnresolvedCrossBlockRegs(allLoopBodyNodes, allLoopVariantRegs)

            // 循环头已经和体块一起完整重分析(含 IfInsn 的比较操作数); 原来单独给头块做的
            // reprocessLoopHeaderBlock 只重跑 mov, inc/add 之类不重跑, 会把 `i+1 < n` 写成 `i < n`。

            // 修复 post-loop 块的数据流: 循环后的块在初始 CFG 构建时继承了循环体的
            // 常量折叠 containerValues (如 rsi = ret_4*ret_4+1-2/2)。
            // 循环体已被 reprocessLoopBodies 重新分析为符号化引用，但 post-loop 块
            // 仍持有旧的常量折叠值。对于循环变量寄存器，post-loop 块中的值应该是
            // 循环的最终结果 (不可静态确定)，所以用寄存器名本身替换 (符号化引用)。
            fixPostLoopBlockDataFlow(node, allLoopBodyNodes, allLoopVariantRegs)
        }
    }

    /**
     * 收集循环体中所有可达的 CFG 节点。
     * 从循环头出发做 DFS，遇到循环头自身 (回边) 则停止。
     * 这会包含循环体内所有嵌套的 if-else 分支。
     * 使用已知的 loopRoute 节点的地址范围来限制 DFS 边界，防止逃逸到循环外。
     */
    private fun collectAllLoopBodyNodes(header: BlockNode): Set<BlockNode> {
        val result = LinkedHashSet<BlockNode>()
        // 从 loopRoute 获取已知的循环体节点作为起始集合
        val routeNodes = LinkedHashSet<BlockNode>()
        for ((_, loopRoute) in header.loopRoutes) {
            routeNodes.addAll(loopRoute)
        }
        result.addAll(routeNodes)

        // 计算已知循环体节点的地址范围，用于约束 DFS 边界
        var minAddr = Long.MAX_VALUE
        var maxAddr = Long.MIN_VALUE
        for (rn in routeNodes) {
            val addr = rn.value.addr
            if (addr < minAddr) minAddr = addr
            if (addr > maxAddr) maxAddr = addr
        }
        // 扩展一些范围以容纳嵌套分支block (它们的地址通常在循环路由节点地址之间)
        val headerAddr = header.value.addr

        // 然后做 DFS 来发现所有在循环体内的 block (嵌套分支中的节点)
        val visited = HashSet<BlockNode>()
        val stack = ArrayDeque<BlockNode>()
        // 从循环头的后继开始 (而不是循环头本身, 避免无限循环)
        for (succ in method.successors(header)) {
            if (succ != header) { // 避免自循环
                stack.addLast(succ)
            }
        }
        visited.add(header) // 将header标记为visited防止回边重访

        while (stack.isNotEmpty()) {
            val current = stack.removeLast()
            if (!visited.add(current)) continue

            val currentAddr = current.value.addr
            // 边界检查：只包含地址在循环体已知节点范围内的节点
            // 循环体节点的地址应该在 [minAddr, maxAddr] 范围内
            // 注意：循环header的地址可能高于或低于body节点
            if (currentAddr < minAddr || currentAddr > maxAddr) {
                continue // 跳过循环体外的节点
            }

            result.add(current)
            // 递归收集复合节点 (IfBlockNode, WhileBlockNode) 的内部子块
            // 这些子块的 CFG 边已被复合节点切断，DFS 无法直接到达
            collectCompoundNodeInternals(current, result)
            for (succ in method.successors(current)) {
                if (succ != header && !visited.contains(succ)) {
                    stack.addLast(succ)
                }
            }
        }
        return result
    }

    /**
     * 递归收集复合节点 (IfBlockNode, WhileBlockNode) 的内部子块。
     * 复合节点在构造时会切断其内部块与外部 CFG 的边，导致 DFS 无法到达它们。
     * 此方法递归遍历复合节点的内部结构，将所有子块添加到结果集中。
     */
    private fun collectCompoundNodeInternals(node: BlockNode, result: MutableSet<BlockNode>) {
        when (node) {
            is IfBlockNode -> {
                // header 块包含条件判断前的语句
                result.add(node.header)
                // then 分支
                node.getThenNode()?.let {
                    result.add(it)
                    collectCompoundNodeInternals(it, result)
                }
                // else 分支
                node.getElseNode()?.let {
                    result.add(it)
                    collectCompoundNodeInternals(it, result)
                }
                // 注意: 不收集 follow 节点，它在 if-else 之后，可能不在循环体内
            }
            is WhileBlockNode -> {
                // 嵌套循环的 header
                result.add(node.header)
                // 循环体入口
                try {
                    val loopNode = node.getLoopNode()
                    result.add(loopNode)
                    collectCompoundNodeInternals(loopNode, result)
                } catch (_: Throwable) { }
            }
        }
    }

    /**
     * 按BFS（广度优先搜索）顺序返回循环体节点。
     * 从循环头的后继开始，按层级顺序遍历，确保前驱节点先于后继节点被处理。
     * 这对于跨block的containerValues传播至关重要：
     * 如果block A计算了 r10 = firstTerm + secondTerm，block B使用 sp_96 = r10，
     * BFS顺序确保A先处理，A的containerValues可以传播到B。
     */
    /**
     * 跨block解析未解析的寄存器引用。
     * 在各block独立重新分析后，某些寄存器引用仍是原始寄存器名（如 "r10"），
     * 因为该寄存器的值是在另一个block中计算的。
     * 此方法收集所有循环体block中寄存器的containerValues，
     * 然后对每个block中未解析的AssignInsn值和CallInsn参数进行补丁式替换。
     * 
     * 为避免TLAB噪声：只使用包含栈变量引用(sp_XX)的值，
     * 纯寄存器链（如 "rax+rdi"）通常是TLAB内部操作，不应传播。
     */
    private fun resolveUnresolvedCrossBlockRegs(
        allLoopBodyNodes: Set<BlockNode>,
        allLoopVariantRegs: Set<String>
    ) {
        // Step 1: 数一数每个寄存器在整个循环体（含循环头）里有几个定义，记下唯一那个。
        //
        // 原来这里每个寄存器只留"最后一个含 sp_ 的容器值"，然后把所有裸名字一律替换 ——
        // 不看这条语句前面寄存器有没有被改过。fibonacci2 里 rcx 在循环体里被写了八次，
        // 结果 `sp_68 = rcx`、`sp_52 = rcx`、`rax = rcx` 全被换成 sp_68，
        // `secondTerm = nextTerm` 就成了 `secondTerm = firstTerm`。
        //
        // 现在的判据：寄存器在循环里只有一个定义，才知道裸名字指的是谁；多于一个就保留
        // 裸名字（拆分器和代码生成本来就认它）。定义按机器指令语义数（InsnWriteEffects），
        // `cdq`、`neg`、调用写 rax 这些都算；指令表里没有的指令出现一次，这个循环整体不替换。
        val nodesToScan = LinkedHashSet<BlockNode>(allLoopBodyNodes)
        val defCount = HashMap<String, Int>()
        val uniqueDef = HashMap<String, AssignInsn>()
        val uniqueDefNode = HashMap<String, BlockNode>()
        for (bodyNode in nodesToScan) {
            for (insn in bodyNode.value.insns) {
                val writes = LinkedHashSet<String>()
                if (insn is AssignInsn && insn.variable is Register) writes.add(insn.variable.toString())
                val raw: Pair<String, String>? = when (insn) {
                    is AssignInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
                    is BasicInsn -> insn.opcode to insn.opStr
                    is CmpInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
                    is IfInsn -> insn.cmpInsn?.oriInsn?.let { it.mnemonic to it.opStr }
                    else -> null
                }
                when {
                    insn is CallInsn -> { writes.add("rax"); writes.add("xmm0") }
                    raw != null -> {
                        val effect = InsnWriteEffects.of(raw.first, raw.second, arm64 = false)
                        if (effect == null) {
                            Logger.INFO("  loop cross-block resolve skipped: unmodeled 0x${insn.addr.toString(16)} ${raw.first} ${raw.second}")
                            return
                        }
                        for (reg in effect.writes) if (dataRegisters.contains(reg)) writes.add(reg)
                    }
                }
                for (reg in writes) {
                    if (!allLoopVariantRegs.contains(reg)) continue
                    defCount[reg] = (defCount[reg] ?: 0) + 1
                    if (insn is AssignInsn && insn.variable.toString() == reg) {
                        uniqueDef[reg] = insn
                        uniqueDefNode[reg] = bodyNode
                    }
                }
            }
        }

        val globalRegValues = HashMap<String, Any>()
        for ((reg, count) in defCount) {
            if (count != 1) continue
            val def = uniqueDef[reg] ?: continue
            val node = uniqueDefNode[reg] ?: continue
            val value = def.value ?: continue
            val valueStr = value.toString()
            // 只保留包含栈变量引用的值（如 "sp_96+rdi"），排除纯常量、纯寄存器名、TLAB噪声
            if (!valueStr.contains("sp_") || valueStr.contains("unresolved")) continue
            // 排除"保存寄存器"模式：rsi = sp_96 之后同一块里 sp_96 又被写了，
            // rsi 装的是旧值，换成 sp_96 读到的就是新值。
            val writtenStackVars = node.value.insns
                .filter { it is AssignInsn && it.variable is Variable }
                .map { (it as AssignInsn).variable.toString() }
            if (value is Variable && writtenStackVars.contains(valueStr)) continue
            globalRegValues[reg] = value
        }

        if (globalRegValues.isEmpty()) return

        // Step 2: 替换。同一块里排在定义前面的使用读到的是上一轮的值，不换。
        for (bodyNode in nodesToScan) {
            val insns = bodyNode.value.insns
            fun usableAt(reg: String, index: Int): Boolean {
                val defNode = uniqueDefNode[reg] ?: return false
                // 定义在别的块: 只有定义所在块支配使用所在块, 这个使用才只可能读到它。
                // 否则循环入口带进来的值也能到达(fibonacci 的头块: rbx 第一轮来自循环前的 `rbx = 1`,
                // 以后各轮来自 latch 的 `rbx = sp_24`, 原来一律换成 sp_24, `n2 存栈` 就成了 `n3 存栈`)。
                if (defNode !== bodyNode) return dominates(defNode, bodyNode)
                val def: IR0Insn = uniqueDef[reg] ?: return false
                val defIndex = insns.indexOf(def)
                return defIndex < 0 || defIndex < index
            }
            for ((index, insn) in insns.withIndex()) {
                if (insn is AssignInsn) {
                    val valueObj = insn.value
                    if (valueObj is String && globalRegValues.containsKey(valueObj) && usableAt(valueObj, index)) {
                        // 跳过XMM寄存器间拷贝指令 (movapd/movaps等)：
                        // 这些指令的value已被XMM copy guard有意设置为源寄存器名，
                        // 不应被跨block解析替换为展开的表达式。
                        val ori = insn.oriInsn
                        if (ori != null && FLOAT_COMMANDS.contains(ori.mnemonic)) {
                            val opStrs = getOpStrs(ori, bodyNode.value)
                            if (opStrs.size >= 2 && FLOAT_REGISTERS.contains(opStrs[0]) && FLOAT_REGISTERS.contains(opStrs[1])) {
                                continue
                            }
                        }
                        insn.value = globalRegValues[valueObj]
                    }
                }
                if (insn is CallInsn) {
                    for ((param, value) in insn.paramMap) {
                        if (value is String && globalRegValues.containsKey(value) && usableAt(value, index)) {
                            insn.paramMap[param] = globalRegValues[value]!!
                        }
                    }
                }
            }
        }
    }

    /**
     * 重新处理循环体block中的AssignInsn指令。
     * 清除该block中被赋值的寄存器的containerValues，然后重新调用对应的指令处理器，
     * 使得值表达式中包含寄存器名（符号引用）而非展开后的常量。
     *
     * @param globalLoopVariantRegs 如果不为null，使用此全局循环变量集合代替仅分析当前block
     */
    private fun reprocessLoopBodyBlock(blockNode: BlockNode, globalLoopVariantRegs: Set<String>? = null) {
        val block = blockNode.value

        // 收集当前block自身被赋值的寄存器和栈变量
        val localAssignedRegs = HashSet<String>()
        for (insn in block.insns) {
            if (insn is AssignInsn && (insn.variable is Register || insn.variable is Variable)) {
                localAssignedRegs.add(insn.variable.toString())
            }
        }

        // 用全局循环变量集合来决定哪些指令需要重新求值，
        // 但只清除当前block中实际被赋值的寄存器的containerValues。
        // 这样不会误清跨block的常量值（如循环前设置的 rbx = " "）
        val loopVariantRegs: Set<String> = if (globalLoopVariantRegs != null) {
            val merged = HashSet(globalLoopVariantRegs)
            merged.addAll(localAssignedRegs)
            merged
        } else {
            localAssignedRegs
        }

        if (loopVariantRegs.isEmpty()) return

        // 标记此block在循环体内，防止寄存器赋值被消除
        block.inLoop = true

        // 清除循环变量寄存器的containerValues。
        // 使用全局循环变量集合，但排除那些持有字符串字面量或对象引用的寄存器
        // （这些通常是循环外设置的常量，如 rbx = " "，不应在循环体内被清除）。
        // 对于持有数值常量的loop-variant寄存器，需要清除它们的containerValues，
        // 因为它们可能在另一个block中被更新（如 firstTerm = secondTerm），
        // 在当前block中应该保持符号化引用。
        val regsToClear = HashSet<String>()
        val variantArrayTypes = HashMap<String, String>()
        regsToClear.addAll(localAssignedRegs)
        // 添加全局循环变量中的寄存器（排除字符串字面量和对象引用）
        // 循环体中的寄存器值可能来自上一次迭代或来自不同的控制流路径，
        // 应该使用符号化引用而非常量展开。
        // 但字符串字面量（如 rbx = " "）和对象引用在循环中通常是不变的常量，不应清除。
        // 注意：UnresolvedInstanceInfo 虽然继承自 InstanceInfo，但它不是实际的对象引用，
        // 而是表示依赖寄存器状态的计算值（如数组元素加载），应该被清除以便重新解析。
        for (reg in loopVariantRegs) {
            if (reg in localAssignedRegs) continue // 已经在清除列表中
            val value = block.getContainerValue(reg) ?: continue
            // 保留字符串字面量和对象引用，但排除 UnresolvedInstanceInfo
            if (value is InstanceFieldInfo && value.className.startsWith("[")) {
                variantArrayTypes[reg] = value.className
            }
            if ((value is InstanceInfo && value !is UnresolvedInstanceInfo && !(value is InstanceFieldInfo && value.className.startsWith("["))) || value is ClassInstanceInfo) continue
            val valueStr = value.toString()
            if (valueStr.startsWith("\"") || valueStr.startsWith("'")) continue
            regsToClear.add(reg)
        }
        block.clearRegisterContainerValues(regsToClear)
        // A row loaded in a previous traversal is a mutable value, not an invariant
        // image object. Keep only its proven array type, with the current register
        // as identity; retaining its old indexed expression freezes the first row.
        for ((reg, descriptor) in variantArrayTypes) {
            block.setContainerValueByName(reg, object : InstanceInfo(0, 0, descriptor) {
                override fun toString() = reg
            })
        }

        // 启用循环重分析模式：防止Expression值的传递展开，保持直接寄存器依赖
        block.loopReprocessing = true
        block.reprocessingDirtyStackVars.clear()
        block.reprocessingAssignedRegisters.clear()

        // 重新构建指令列表
        val oldInsns = ArrayList(block.insns)
        block.insns.clear()

        for (insn in oldInsns) {
            if (insn is AssignInsn && insn.oriInsn != null) {
                val csInsn = insn.oriInsn!!
                // 跟初始分析一样把 ip 推到下一条指令。原来重分析时 ip 停在初始分析结束的位置，
                // 本块内每次 setContainerValue 记下的 localDefIp 全是同一个值，
                // handle_mov 里"寄存器存进槽之后又被改过"的判断就永远不成立 ——
                // fibonacci2 尾部 `sp_52 = rcx; rcx = sp_72; rax = [sp_52]` 被展开成 `rax = rcx`，
                // nextTerm 就此丢掉。
                val asmIndex = method.getIndexOfAsmInsn(csInsn.address)
                if (asmIndex >= 0) method.getAsmInsnByIndex(asmIndex + 1)?.let { block.ip = it.address }
                block.addInsn(BasicInsn(csInsn.address, csInsn.mnemonic, csInsn.opStr))

                try {
                    when (csInsn.mnemonic) {
                        "mov", "movsx", "movzx", "movsxd", "movss", "movsd", "movq",
                        "movdqa", "movdqu", "movaps", "movapd" -> handle_mov(block, csInsn)
                        in VEX_MOV_COMMANDS -> handle_mov(block, csInsn)
                        "add", "addsd" -> handle_binocular(block, csInsn, "+")
                        "sub", "subsd" -> handle_binocular(block, csInsn, "-")
                        "mul", "imul" -> handle_mul_div(block, csInsn, "*")
                        "neg" -> handle_negate(block, csInsn)
                        "cmovl" -> handle_signed_select(block, csInsn)
                        "div", "idiv" -> handle_mul_div(block, csInsn, "/")
                        "mulsd" -> handle_binocular(block, csInsn, "*")
                        "divsd" -> handle_binocular(block, csInsn, "/")
                        "and" -> handle_binocular(block, csInsn, "&")
                        "or" -> handle_binocular(block, csInsn, "|")
                        "xor" -> handle_binocular(block, csInsn, "^")
                        "xorpd", "xorps" -> handle_xor_float(block, csInsn)
                        "vpxor", "vxorpd", "vxorps" -> handle_xor_float(block, csInsn)
                        "vaddsd", "vaddss" -> handle_binocular(block, csInsn, "+")
                        "vsubsd", "vsubss" -> handle_binocular(block, csInsn, "-")
                        "vmulsd", "vmulss" -> handle_binocular(block, csInsn, "*")
                        "vdivsd", "vdivss" -> handle_binocular(block, csInsn, "/")
                        "inc" -> handle_inc_dec(block, csInsn, "+")
                        "dec" -> handle_inc_dec(block, csInsn, "-")
                        "shl", "sal" -> handle_binocular(block, csInsn, "<<")
                        "shr", "sar" -> handle_binocular(block, csInsn, ">>")
                        "lea" -> handle_lea(block, csInsn)
                        "movabs" -> handle_movabs(block, csInsn)
                        else -> {
                            block.removeLastInsn() // 移除BasicInsn
                            block.addInsn(insn) // 保留原始指令
                        }
                    }
                } catch (t: Throwable) {
                    // 出错时保留原始指令
                    block.removeLastInsn()
                    block.addInsn(insn)
                }
            } else if (insn is CallInsn) {
                // CallInsn参数值需要更新：循环变量寄存器的参数值在初始分析时被常量折叠，
                // 需要用当前的containerValues（已重新计算）重新获取
                for ((param, value) in insn.paramMap) {
                    // A proved region uses the current register, not its prior assignment expression.
                    if (value is Register && method.nativeApiCalls[insn.addr]?.resultBindings != null) continue
                    if (param.location is io.vlinx.image.analyzer.ir0.operand.RegOperand) {
                        val regName = (param.location as io.vlinx.image.analyzer.ir0.operand.RegOperand).topReg
                        if (loopVariantRegs.contains(regName)) {
                            // 从containerValues获取重新计算后的值：
                            // 此时前面的mov/add等指令已经重新执行过handle_xxx，containerValues已更新
                            val newValue = block.getContainerValue(regName)
                            if (newValue != null) {
                                val type = io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile,insn.target)?.arguments?.get(regName)
                                insn.paramMap[param] = if (type == "int") newValue.toString().toLongOrNull()?.toInt() ?: newValue else newValue
                            } else {
                                // containerValue为空（被清除且未重新赋值），使用寄存器名作为符号引用
                                insn.paramMap[param] = regName
                            }
                        }
                    }
                }
                block.addInsn(insn)
            } else if (insn is AssignInsn && insn.retAssign && insn.variable is io.vlinx.image.analyzer.ir0.variable.Variable) {
                // Synthetic return assignments have no native MOV and therefore
                // bypass the instruction replay above. They still overwrite the
                // register: a saved loop counter must not alias a later result.
                block.ip = insn.addr + 1
                block.setVariableValue(insn.variable as io.vlinx.image.analyzer.ir0.variable.Variable, insn.value)
                block.setContainerValueByName(insn.variable.toString(), insn.value)
                block.reprocessingAssignedRegisters.add(insn.variable.toString())
                block.addInsn(insn)
            } else if (insn is IfInsn && insn.cmpInsn?.oriInsn != null) {
                // 循环体内的IfInsn也需要重新解析比较操作数，但仅限于涉及栈变量的比较。
                // 例如 Fibonacci 中的条件判断 cmp edi, [rbp-0x64] 涉及栈变量 sp_100 (n)，
                // 应该被重新解析。而 TLAB 内部的比较 (如 cmp edi, -9) 不涉及栈变量，不需要重新解析，
                // 否则会将已经常量折叠的条件 (如 if(1<-9)→false) 变成不确定的条件 (if(rdi<-9))，
                // 导致代码生成器输出更多噪声分支。
                // 扩展：也重新解析涉及循环变量寄存器的比较指令。
                // 例如 cmp r11d, r10d 中 r11 和 r10 在循环体中被重新赋值（如从数组加载），
                // 初始分析时被常量折叠为 arr[1] > arr[1+1]，但实际应为 arr[rbp] > arr[rbp+1]。
                val cmpCsInsn = insn.cmpInsn!!.oriInsn!!
                val opStr = cmpCsInsn.opStr
                val stackReg = stackRegister // rbp or rsp
                val involvesStackVar = opStr.contains(stackReg) || opStr.contains("rbp") || opStr.contains("rsp")
                // 检查比较操作数是否涉及循环变量寄存器
                val cmpOpStrs = opStr.split(',').map { it.trim() }
                val involvesLoopVariantReg = cmpOpStrs.any { op ->
                    val topReg = try { Register(op.trim(), block).toString() } catch (_: Throwable) { op.trim() }
                    loopVariantRegs.contains(topReg)
                }
                
                if (involvesStackVar || involvesLoopVariantReg) {
                    val opStrs = opStr.split(',').map { it.trim() }
                    if (opStrs.size == 2) {
                        try {
                            val newLeft = conditionalRead(cmpCsInsn.address, opStrs[0]) ?: DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, cmpCsInsn).value
                            if (cmpCsInsn.mnemonic == "test") {
                                val newRight = integerCompareImmediate(cmpCsInsn) ?: conditionalRead(cmpCsInsn.address, opStrs[1]) ?: DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, cmpCsInsn).value
                                if (newLeft.toString() == newRight.toString()) {
                                    insn.leftStmt = newLeft
                                    insn.leftValue = newLeft
                                } else {
                                    insn.leftStmt = Expression(newLeft, "&", newRight)
                                    insn.leftValue = Expression(newLeft, "&", newRight)
                                }
                                insn.rightStmt = 0
                                insn.rightValue = 0
                            } else {
                                val newRight = integerCompareImmediate(cmpCsInsn) ?: conditionalRead(cmpCsInsn.address, opStrs[1]) ?: DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, cmpCsInsn).value
                                insn.leftStmt = newLeft
                                insn.rightStmt = newRight
                                insn.leftValue = newLeft
                                insn.rightValue = newRight
                            }
                        } catch (_: Throwable) {
                            // 出错时保留原始值
                        }
                    }
                }
                block.addInsn(insn)
            } else {
                // 其他指令保持不变
                block.addInsn(insn)
            }
        }

        // 重置循环重分析标记
        block.loopReprocessing = false
    }

    /**
     * 修复循环后续块 (post-loop blocks) 的数据流。
     *
     * 问题: 初始 CFG 构建时, enterNewBlock 把循环体最后一个 block 的 containerValues
     * 复制到 post-loop 块。那时循环体还没有被 reprocessLoopBodies 重新分析,
     * 所以 post-loop 块的 containerValues 持有常量折叠的表达式
     * (如 rsi = ret_4*ret_4+1-2/2), 而非循环变量的符号引用。
     *
     * 修复: 对循环后继块中的循环变量寄存器, 将其 containerValues 替换为寄存器名本身,
     * 同时更新已有的 CallInsn paramMap 中引用了这些旧值的条目。
     */
    private val restoredLoopExitRegisters = HashSet<String>()

    private fun fixPostLoopBlockDataFlow(
        loopHeader: BlockNode,
        allLoopBodyNodes: Set<BlockNode>,
        allLoopVariantRegs: Set<String>
    ) {
        // 找到循环头的后继块中不属于循环体的块 (即 post-loop 出口块)
        val postLoopBlocks = mutableSetOf<BlockNode>()
        for (successor in method.successors(loopHeader)) {
            if (!allLoopBodyNodes.contains(successor)) {
                postLoopBlocks.add(successor)
            }
        }
        for (bodyNode in allLoopBodyNodes) {
            for (successor in method.successors(bodyNode)) {
                if (!allLoopBodyNodes.contains(successor) && successor != loopHeader) {
                    postLoopBlocks.add(successor)
                }
            }
        }

        if (postLoopBlocks.isEmpty()) return

        // A nonterminal exit can copy the current induction value before any
        // downstream call. Its final-iteration spill is not defined on a
        // zero-trip path. Recover the actual native register at this read.
        for (post in postLoopBlocks) for (copy in post.value.insns.filterIsInstance<AssignInsn>()) {
            val native = copy.oriInsn ?: continue
            if (native.mnemonic != "mov") continue
            val source = native.opStr.substringAfterLast(',').trim()
            if (NativeValueFlow.register(source) == null ||
                io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(source) != 4) continue
            if (copy.value.toString().matches(Regex("sp_\\d+")) && nativeLoopScalars?.dependsOnLoop(native.address,source) == true) {
                copy.value = NativeValueFlow.register(source)!!.name
            }
        }

        // 识别真正的循环携带变量 (loop-carried variables):
        // 在循环体中既被写入又在写入前被读取的寄存器。
        // 它们的值依赖于循环迭代次数, 不能用单次迭代的表达式表示。
        // 注意: 必须按地址顺序跨所有循环体 block 进行分析 (而非 per-block),
        // 因为同一迭代内前面 block 写入的寄存器在后面 block 读取不算"循环携带"。
        // 例如 block1: rdi = rsi; rdi = rdi*rax; block2: rax = rdi; 
        // 这里 rdi 在 block2 被读取, 但在同一迭代的 block1 已被写入, 不是循环携带。
        val loopCarriedRegs = HashSet<String>()
        val globalAssigned = HashSet<String>()
        val readBeforeWrite = HashSet<String>()
        val sortedBodyBlocks = allLoopBodyNodes
            .filter { it != loopHeader }
            .sortedBy { it.value.addr }
        for (bodyNode in sortedBodyBlocks) {
            for (insn in bodyNode.value.insns) {
                if (insn is AssignInsn) {
                    val varName = insn.variable.toString()
                    // 收集 RHS 中引用的寄存器
                    val valueStr = insn.value?.toString() ?: ""
                    for (reg in allLoopVariantRegs) {
                        if (!dataRegisters.contains(reg)) continue
                        if (valueStr.contains(reg) && !globalAssigned.contains(reg)) {
                            readBeforeWrite.add(reg)
                        }
                    }
                    if (dataRegisters.contains(varName)) {
                        globalAssigned.add(varName)
                    }
                }
            }
        }
        for (reg in readBeforeWrite) {
            if (allLoopVariantRegs.contains(reg)) {
                loopCarriedRegs.add(reg)
            }
        }
        // 也加入循环条件中引用的寄存器 (如 while(rbp<=var36) 中的 rbp)
        for (insn in loopHeader.value.insns) {
            if (insn is IfInsn) {
                val leftStr = insn.leftStmt?.toString() ?: ""
                val rightStr = insn.rightStmt?.toString() ?: ""
                for (reg in allLoopVariantRegs) {
                    if (!dataRegisters.contains(reg)) continue
                    if (leftStr.contains(reg) || rightStr.contains(reg)) {
                        loopCarriedRegs.add(reg)
                    }
                }
            }
        }

        // A value produced during the final iteration is also live on an exit,
        // even when it is not loop-carried (for example an idiv quotient).
        // Restore direct native register copies at exit joins before the old
        // single-path expression can escape into IR1. Do not rewrite call
        // arguments: the copy's destination may be overwritten before a call.
        for (postBlock in postLoopBlocks) {
            // Shared terminal joins can receive either a loop result or a value
            // from a path bypassing the loop. Intermediate exits retain their
            // existing reconstruction until their downstream uses are modeled.
            if (!postBlock.value.terminal) continue
            for (insn in postBlock.value.insns) {
                if (insn !is AssignInsn) continue
                // Revisit expanded arithmetic, not a known object or constant
                // identity. Those values have separate reference-flow handling.
                if ((insn.value as? io.vlinx.image.analyzer.ir0.analysis.data.Expression)?.isArithmetic() != true) continue
                val native = insn.oriInsn ?: continue
                if (native.mnemonic != "mov") continue
                val operands = getOpStrs(native, postBlock.value)
                if (operands.size != 2 || operands[1] !in dataRegisters) continue
                val source = Register(operands[1], postBlock.value).toString()
                if (source !in allLoopVariantRegs) continue
                // Only the incoming value is stale. A later call or local write
                // establishes a new value which must retain its own identity.
                val startIndex = method.getIndexOfAsmInsn(postBlock.value.addr)
                val useIndex = method.getIndexOfAsmInsn(native.address)
                if (startIndex < 0 || useIndex < startIndex) continue
                val overwritten = (startIndex until useIndex).any { index ->
                    val prior = method.getAsmInsnByIndex(index) ?: return@any true
                    val effects = io.vlinx.image.analyzer.ir1.analysis.InsnWriteEffects.of(prior.mnemonic, prior.opStr, false)
                    effects == null || source in effects.writes
                }
                if (!overwritten) {
                    insn.value = source
                    restoredLoopExitRegisters.add(source)
                }
            }
        }

        if (loopCarriedRegs.isEmpty()) return

        for (postBlock in postLoopBlocks) {
            val block = postBlock.value

            // 更新 containerValues: 仅将循环携带寄存器的值替换为寄存器名本身
            for (reg in loopCarriedRegs) {
                val oldValue = block.getContainerValue(reg)
                if (oldValue != null && oldValue.toString() != reg) {
                    block.setContainerValueByName(reg, reg)
                }
            }

            // 更新已有的 CallInsn paramMap
            for (insn in block.insns) {
                if (insn is CallInsn) {
                    for ((param, value) in insn.paramMap) {
                        if (param.location is io.vlinx.image.analyzer.ir0.operand.RegOperand) {
                            val regName = (param.location as io.vlinx.image.analyzer.ir0.operand.RegOperand).topReg
                            if (loopCarriedRegs.contains(regName)) {
                                insn.paramMap[param] = regName
                            }
                        }
                    }
                }
            }
        }
    }

    override fun analyzeAsmInsns(blockNode: BlockNode, processNewBlock: Boolean) {


        val block = blockNode.value

        for (i in blockNode.value.asmIndex until method.getAsmInsnsSize()) {
            // 模拟执行，取一条命令，更新一次IP
            val insn = method.getAsmInsnByIndex(i)!!
            if (AppOptions.debug && options.parseMethodInvoke) {
                Logger.DEBUG("Analyze: ${InsnUtils.insnToStr(insn)}")
            }
            method.getAsmInsnByIndex(i + 1)?.let { block.ip = it.address }

            // 需要结合多条语句分析，因此需要提取prevInsn
            var prevInsn: CsInsn? = null
            if (i > 0) {
                prevInsn = method.getAsmInsnByIndex(i - 1)!!
            }

            try {
                // 检测可跳过的语句
                if (shouldSkip(insn, prevInsn, block)) {
                    continue
                }

                if (insn.mnemonic == "mov") {
                    val memory = NativeValueFlow.memory(insn.opStr.substringAfter(",").trim())
                    if (memory?.bytes == 4 && memory.offset == 0L && memory.index == null) {
                        val row = nativeArrayRegister(insn.address, memory.base, true)
                        val end = row?.let { io.vlinx.image.analyzer.ir1.analysis.NativeManagedWriteBarrier.continuation(method, insn.address, it.className) }
                        if (end != null) {
                            if (processNewBlock) enterNewBlock(blockNode, method.getIndexOfAsmInsn(end))
                            break
                        }
                    }
                }

                // AsmInsn先转换成最基础的BasicInsn，后面匹配到相应的类型语句后移除
                block.addInsn(BasicInsn(insn.address, insn.mnemonic, insn.opStr))
                val creation = nativeArrayCreations[insn.address]
                if (creation != null) {
                    val value = createdArray(creation)
                    val type = io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(creation.descriptor)
                    val local = NativeScalarLocal(value.toString(), type)
                    val length = "arg${method.entryParameterTypes.keys.indexOf(creation.length)}"
                    block.removeLastInsn()
                    block.addInsn(AssignInsn(insn.address, local, NativeArrayCreation(creation.descriptor, length), false, null))
                    block.setContainerValueByName(creation.result, value)
                    method.nativeScalarCalls.add(insn.address)
                    if (processNewBlock) enterNewBlock(blockNode, method.getIndexOfAsmInsn(creation.end))
                    break
                }
                if (insn.mnemonic != "call" && insn.address in method.nativeApiCalls) {
                    handle_call(block, insn)
                    if (processNewBlock) enterNewBlock(blockNode, method.getIndexOfAsmInsn(method.nativeApiCalls.getValue(insn.address).continuation))
                    break
                }

                // 是否与when下面的情况macth
                var matched = true

                when (insn.mnemonic) {
                    "sub" -> handle_binocular(block, insn, "-")
                    "subsd" -> handle_binocular(block, insn, "-")
                    "add" -> handle_binocular(block, insn, "+")
                    "addsd" -> handle_binocular(block, insn, "+")
                    "mulsd" -> handle_binocular(block, insn, "*")
                    "divsd" -> handle_binocular(block, insn, "/")
                    // TODO 测试乘法指令
                    "mul" -> handle_mul_div(block, insn, "*")
                    "imul" -> handle_mul_div(block, insn, "*")
                    "neg" -> handle_negate(block, insn)
                    "cmovl" -> if (!handle_flag_select(block, insn)) handle_signed_select(block, insn)
                    in FLAG_SELECT_COMMANDS -> handle_flag_select(block, insn)
                    "div" -> handle_mul_div(block, insn, "/")
                    "idiv" -> handle_mul_div(block, insn, "/")
                    "and" -> handle_binocular(block, insn, "&")
                    "or" -> handle_binocular(block, insn, "|")
                    "xor" -> handle_binocular(block, insn, "^")
                    // SSE 浮点异或：xorpd/xorps，常见用法 xorpd reg, reg 将寄存器清零
                    "xorpd", "xorps" -> handle_xor_float(block, insn)
                    "inc" -> handle_inc_dec(block, insn, "+")
                    "dec" -> handle_inc_dec(block, insn, "-")
                    "shl" -> handle_binocular(block, insn, "<<")
                    "shr" -> handle_binocular(block, insn, ">>")
                    "sal" -> handle_binocular(block, insn, "<<")
                    "sar" -> handle_binocular(block, insn, ">>")
                    "movabs" -> handle_movabs(block, insn)
                    "mov" -> handle_mov(block, insn)
                    // 单精度浮点数
                    "movss" -> handle_mov(block, insn)
                    // 双精度浮点数
                    "movsd" -> handle_mov(block, insn)
                    // 专门用于低位寄存器向高位寄存器传值
                    // 传值过程中会用低位的符号位填充高位位置
                    "movsx" -> handle_mov(block, insn)
                    // 适用于无符号的低位寄存器向高位寄存器传值
                    "movzx" -> handle_mov(block, insn)
                    // 32位到64位的符号扩展传值
                    "movsxd" -> handle_mov(block, insn)
                    "movq" -> handle_mov(block, insn)
                    "movdqa" -> handle_mov(block, insn)
                    "movdqu" -> handle_mov(block, insn)
                    "movaps" -> handle_mov(block, insn)
                    "movapd" -> handle_mov(block, insn)
                    // AVX: 与上面的 SSE 指令一一对应, 只是多了不破坏源操作数的三操作数形式
                    in VEX_MOV_COMMANDS -> handle_mov(block, insn)
                    "vaddsd", "vaddss" -> handle_binocular(block, insn, "+")
                    "vsubsd", "vsubss" -> handle_binocular(block, insn, "-")
                    "vmulsd", "vmulss" -> handle_binocular(block, insn, "*")
                    "vdivsd", "vdivss" -> handle_binocular(block, insn, "/")
                    "vpxor", "vxorpd", "vxorps" -> handle_xor_float(block, insn)
                    "vpand", "vandpd", "vandps" -> handle_binocular(block, insn, "&")
                    "vpor", "vorpd", "vorps" -> handle_binocular(block, insn, "|")
                    "vucomisd", "vucomiss" -> handle_cmp(block, insn)
                    "lea" -> handle_lea(block, insn)
                    "call" -> {
                        handle_call(block, insn)
                        method.nativeApiCalls[insn.address]?.let { lifted ->
                            if (processNewBlock) enterNewBlock(blockNode, method.getIndexOfAsmInsn(lifted.continuation))
                        }
                        if (insn.address in method.nativeApiCalls) break
                        // SVM 抛异常的那几个方法一定不返回。调用不终结基本块，于是它后面
                        // 那段代码被并进了同一个块，凭空多出一条"从异常路径流到正常代码"的
                        // 边；有了这条边，真正的循环头就不再支配自己的回边起点，循环认不出来
                        // (fibonacci2 实测：数组越界检查那支把整个循环带没了)。
                        // 调用后面还会追加一条接收返回值的赋值，所以按地址找这条调用本身
                        if (neverReturns(block.insns.lastOrNull { it is CallInsn && it.addr == insn.address })) break
                    }
                    "test" -> handle_cmp(block, insn)
                    "cmp" -> handle_cmp(block, insn)
                    // SSE 浮点比较：ucomisd/ucomiss 比较双精度/单精度浮点数并设置标志位
                    "ucomisd", "ucomiss" -> handle_cmp(block, insn)
                    // lock cmpxchg: CAS原子比较交换，隐式比较rax与目标操作数并设置ZF
                    // 为后续je/jne提供CmpInsn，确保CFG正确分割
                    "lock cmpxchg" -> handle_lock_cmpxchg(block, insn)
                    // 涉及到cfg变化
                    "jmp" -> {
                        val targetAddr = handle_jmp(block, insn)
                        if (targetAddr != -1L) {
                            val targetIndex = method.getIndexOfAsmInsn(targetAddr)
                            if (processNewBlock) {
                                enterNewBlock(blockNode, targetIndex)
                            }
                            break
                        }
                    }

                    "ret" -> {
                        handle_ret(block, insn)
                        break
                    }

                    else -> {
                        matched = false
                    }
                }

                if (matched) {
                    continue
                }

                // 涉及到cfg变化
                if (JCC_MNEMONICS.contains(insn.mnemonic)) {
                    // A skipped thread poll has no CmpInsn. Do not let that
                    // erase the adjacent RET when both native paths are a
                    // value-preserving runtime safepoint tail exit.
                    val next = method.getAsmInsnByIndex(i + 1)
                    val targetName = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(insn.opStr)?.let {
                        method.binaryFile.svmMapping().getMethodName(it)?.substringBefore('(')
                    }
                    if (io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.canFallThrough(
                            insn.mnemonic, next?.mnemonic, targetName)) {
                        block.removeLastInsn()
                        continue
                    }
                    val targetAddr = handle_jcc(block, insn, i)
                    // 符合条件的jcc才会进入新的block，不然就直接丢弃这个block了
                    if (targetAddr != -1L) {
                        if (processNewBlock) {
                            splitBlocks(blockNode, i, targetAddr)
                        }
                        break
                    }
                }
            } catch (t: Throwable) {
                Logger.ERROR("Parse ${InsnUtils.insnToStr(insn)} error: " + ExceptionUtils.getExceptionInfo(t))
            }
        }

        return
    }

    /** Structural width operations require a proved scalar input. Legacy
     * untyped IR0 locations may still denote compressed references or runtime
     * state; do not turn those into Java numeric expressions speculatively. */
    private fun hasBoundScalar(value: Any?): Boolean {
        if (NativeScalarOperation.contains(value)) return true
        if (value is io.vlinx.image.analyzer.ir0.analysis.data.Expression) return value.items.any(::hasBoundScalar)
        val index = Regex("arg(\\d+)").matchEntire(value.toString())?.groupValues?.get(1)?.toIntOrNull() ?: return false
        return method.entryParameterTypes.values.elementAtOrNull(index) in setOf("int", "long")
    }

    private fun handle_negate(block: Block, insn: CsInsn) {
        val operand = getOpStrs(insn, block).singleOrNull() ?: return
        val bytes = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) ?: return
        if (bytes !in setOf(4, 8)) return
        val target = DynamicAsmOpExpression(operand, block, Location.TARGET, insn).value
        val value = DynamicAsmOpExpression(operand, block, Location.SOURCE, insn).value
        if (value is InstanceInfo || !hasBoundScalar(value)) return
        applyAssign(target, NativeScalarOperation("negate", bytes, listOf(value)), block, insn)
    }

    /** 操作数(寄存器)当前的值含有 setcc/cmovcc 生成的比较选择。 */
    private fun flagSelected(block: Block, insn: CsInsn, operand: String): Boolean {
        if (NativeValueFlow.register(operand) == null) return false
        fun has(value: Any?, depth: Int = 0): Boolean = depth < 16 && when (value) {
            is NativeScalarOperation -> value.operation.startsWith("flagSelect:") ||
                (value.operation.startsWith("integer:") || value.operation == "cast") && value.arguments.any { has(it, depth + 1) }
            is io.vlinx.image.analyzer.ir0.analysis.data.Expression -> value.items.any { has(it, depth + 1) }
            else -> false
        }
        val value = DynamicAsmOpExpression(operand, block, Location.SOURCE, insn).value
        return has(value) || has(block.getContainerValue(Register(operand, block).toString()))
    }

    /** 8 位或 16 位通用子寄存器的宽度(1 或 2)，其余返回 null。 */
    private fun subRegisterWidth(operand: String): Int? {
        val eightBit = setOf("al", "bl", "cl", "dl", "sil", "dil", "bpl", "ah", "bh", "ch", "dh") + (8..15).map { "r${it}b" }
        val sixteenBit = setOf("ax", "bx", "cx", "dx", "si", "di", "bp") + (8..15).map { "r${it}w" }
        return when (operand.trim()) { in eightBit -> 1; in sixteenBit -> 2; else -> null }
    }

    private val ASSIGN_TRACE: Set<Long> = System.getenv("NIA_ASSIGN_TRACE")?.split(',')?.mapNotNull { NativeValueFlow.number(it.trim()) }?.toSet() ?: emptySet()

    /**
     * 读寄存器时 DynamicAsmOpExpression 有时只给出寄存器名(比如 32 位读 64 位寄存器)。
     * 寄存器里装的是已证明的类型化整数运算时，换成这个值，让后续运算保留类型并当场固定取值。
     */
    private fun heldScalar(block: Block, operand: String, value: Any?): Any? {
        if (!options.parseMethodInvoke) return value
        val register = NativeValueFlow.register(operand)?.name ?: return value
        if (value?.toString() != register) return value
        val held = block.getContainerValue(register)
        if (held !is NativeScalarOperation) return value
        // 循环里被改写过的寄存器：容器里存的是某一次遍历的值，不能拿来代替寄存器本身。
        val at = block.ip.takeIf { it > 0 }?.let { next -> method.getAsmInsnByIndex(method.getIndexOfAsmInsn(next) - 1)?.address }
        if (at != null && variesAcrossPaths(at, operand)) return value
        return held
    }

    private fun selfBound(container: Register, value: Any?, insn: CsInsn, block: Block): Boolean {
        val name = container.toString()
        if (NativeValueFlow.register(name)?.name != name || name.startsWith("xmm")) return false
        val width = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(insn.opStr.substringBefore(',').trim())
        if (width !in setOf(4, 8)) return false
        if (value is NativeScalarOperation) {
            // 值里引用了寄存器名(不论是不是目标自己)，就是引用了那个寄存器"此刻"的值；
            // 往外传播后寄存器一旦被改写，展开出来的就是别的值。
            return GENERAL_REGISTER_TOKEN.containsMatchIn(value.toString())
        }
        val source = NativeValueFlow.register(value?.toString() ?: return false)?.name ?: return false
        if (source != value.toString() || source == name) return false
        val operand = insn.opStr.substringAfterLast(',').trim()
        return insn.mnemonic == "mov" && NativeValueFlow.register(operand)?.name == source && variesAcrossPaths(insn.address, operand)
    }


    private data class FlagCompare(val address: Long, val kind: String, val bytes: Int, val left: Any?, val right: Any?)
    private var lastFlagCompare: FlagCompare? = null

    /**
     * 往回找设置标志位的 cmp/test。中间只允许不改标志位的指令，并且每条都只有
     * 顺序执行这一个前驱：一旦有别的路径汇入，标志位就可能来自另一条比较。
     */
    private fun flagCompareFor(insn: CsInsn): FlagCompare? {
        val flow = nativeArrayRegisterFlow ?: return null
        val recorded = lastFlagCompare ?: return null
        var index = method.getIndexOfAsmInsn(insn.address)
        var at = insn
        while (true) {
            val previous = method.getAsmInsnByIndex(index - 1) ?: return null
            if (flow.predecessors[at.address] != setOf(previous.address)) return null
            if (previous.mnemonic in setOf("cmp", "test")) return recorded.takeIf { it.address == previous.address }
            val neutral = previous.mnemonic in setOf("mov", "movzx", "movsx", "movsxd", "movabs", "lea", "nop") ||
                previous.mnemonic.startsWith("set") || previous.mnemonic.startsWith("cmov") ||
                previous.mnemonic == "xchg" && previous.opStr.replace(" ", "") == "ax,ax"
            if (!neutral) return null
            at = previous
            index--
        }
    }

    /**
     * setcc 把比较结果写成 0/1，cmovcc 按比较结果二选一。按前面那条 cmp/test
     * 的操作数(取比较当时的值)生成条件表达式。
     */
    private fun handle_flag_select(block: Block, insn: CsInsn): Boolean {
        if (!options.parseMethodInvoke) return false
        val set = insn.mnemonic.startsWith("set")
        val cc = normalizeCondition(insn.mnemonic.removePrefix(if (set) "set" else "cmov")) ?: return false
        val operands = getOpStrs(insn, block)
        if (operands.size != (if (set) 1 else 2)) return false
        val compare = flagCompareFor(insn) ?: return false
        if (compare.kind == "test" && cc in setOf("b", "ae")) return false
        if (set) {
            if (NativeValueFlow.register(operands[0]) == null) return false
            val target = DynamicAsmOpExpression(operands[0], block, Location.TARGET, insn).value
            applyAssign(target, NativeScalarOperation("flagSelect:$cc:${compare.bytes}:${compare.kind}", 4,
                listOf(compare.left, compare.right, 1, 0)), block, insn)
            return true
        }
        val bytes = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operands[0]) ?: return false
        if (bytes !in setOf(4, 8)) return false
        val source = heldScalar(block, operands[1], DynamicAsmOpExpression(operands[1], block, Location.SOURCE, insn).value)
        val old = heldScalar(block, operands[0], DynamicAsmOpExpression(operands[0], block, Location.SOURCE, insn).value)
        val target = DynamicAsmOpExpression(operands[0], block, Location.TARGET, insn).value
        val strings = listOf(source, old).all { it is io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo }
        if (bytes == 8 && strings) {
            applyAssign(target, NativeScalarOperation("flagSelectRef:$cc:${compare.bytes}:${compare.kind}:java.lang.String", 8,
                listOf(compare.left, compare.right, source, old)), block, insn)
            return true
        }
        if (listOf(source, old).any { it is InstanceInfo || it is ClassInstanceInfo }) return false
        val scalar = { v: Any? -> v is Number || NativeValueFlow.number(v.toString()) != null || hasBoundScalar(v) ||
            NativeValueFlow.register(v.toString()) != null }
        if (!scalar(source) || !scalar(old)) return false
        applyAssign(target, NativeScalarOperation("flagSelect:$cc:${compare.bytes}:${compare.kind}", bytes,
            listOf(compare.left, compare.right, source, old)), block, insn)
        return true
    }

    private fun normalizeCondition(cc: String): String? = when (cc) {
        "e", "z" -> "e"; "ne", "nz" -> "ne"
        "l", "nge" -> "l"; "le", "ng" -> "le"; "g", "nle" -> "g"; "ge", "nl" -> "ge"
        "b", "c", "nae" -> "b"; "be", "na" -> "be"; "a", "nbe" -> "a"; "ae", "nb", "nc" -> "ae"
        "s" -> "s"; "ns" -> "ns"
        else -> null
    }

    private fun handle_signed_select(block: Block, insn: CsInsn) {
        val operands = getOpStrs(insn, block)
        if (operands.size != 2) return
        val bytes = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operands[0]) ?: return
        if (bytes !in setOf(4, 8)) return
        val previous = method.getAsmInsnByIndex(method.getIndexOfAsmInsn(insn.address) - 1) ?: return
        val compare = getOpStrs(previous, block)
        if (compare.size != 2 || compare[0] != compare[1] || previous.mnemonic != "test" ||
            io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(compare[0]) != bytes) return
        val source = DynamicAsmOpExpression(operands[1], block, Location.SOURCE, insn).value
        val old = DynamicAsmOpExpression(operands[0], block, Location.SOURCE, insn).value
        val tested = DynamicAsmOpExpression(compare[0], block, Location.SOURCE, insn).value
        if (listOf(source, old, tested).any { it is InstanceInfo } ||
            listOf(source, old, tested).none(::hasBoundScalar)) return
        val target = DynamicAsmOpExpression(operands[0], block, Location.TARGET, insn).value
        applyAssign(target, NativeScalarOperation("selectLess", bytes, listOf(tested, 0, source, old)), block, insn)
    }

    private fun handle_mul_div(block: Block, insn: CsInsn, symbol: String) {
        val opStrs = getOpStrs(insn, block)

        if (symbol == "*" && opStrs.size == 2) {
            val flow = nativeArrayRegisterFlow
            if(flow != null && opStrs.all { io.vlinx.image.analyzer.ir1.analysis.NativeSignedIntExtension.prove(flow,insn.address,it) }) {
                val target = DynamicAsmOpExpression(opStrs[0],block,Location.TARGET,insn).value
                val arguments = opStrs.map { DynamicAsmOpExpression(it,block,Location.SOURCE,insn).value }
                applyAssign(target,NativeScalarOperation("multiply",8,arguments),block,insn)
                return
            }
        }
        // 两操作数的整数乘法(imul rsi, rdi)：两边都是已证明的整数时建成类型化乘法。
        if (symbol == "*" && opStrs.size == 2 && options.parseMethodInvoke) {
            val width = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(opStrs[0])
            if (width in setOf(4, 8)) {
                val left = heldScalar(block, opStrs[0], DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, insn).value)
                val right = heldScalar(block, opStrs[1], DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, insn).value)
                val proved = { v: Any? -> hasBoundScalar(v) || v is Number || v != null && NativeValueFlow.number(v.toString()) != null }
                if (proved(left) && proved(right) && (hasBoundScalar(left) || hasBoundScalar(right))) {
                    val target = DynamicAsmOpExpression(opStrs[0], block, Location.TARGET, insn).value
                    applyAssign(target, NativeScalarOperation("multiply", width!!, listOf(left, right)), block, insn)
                    return
                }
            }
        }
        if (symbol == "*" && opStrs.size in setOf(1, 3)) run native@ {
            val operand = opStrs[0]
            val bytes = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand)
                ?: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.memory(operand)?.bytes
            if (bytes in setOf(4, 8)) {
                val width = bytes!!
                val low = if (width == 4) "eax" else "rax"
                val high = if (width == 4) "edx" else "rdx"
                val first = if (opStrs.size == 1) low else if (opStrs.size == 3) opStrs[1] else operand
                val second = if (opStrs.size == 1) operand else opStrs.last()
                val left = heldScalar(block, first, DynamicAsmOpExpression(first, block, Location.SOURCE, insn).value)
                val right = heldScalar(block, second, DynamicAsmOpExpression(second, block, Location.SOURCE, insn).value)
                if (!hasBoundScalar(left) && !hasBoundScalar(right)) return@native
                if (opStrs.size > 1) {
                    val target = DynamicAsmOpExpression(operand, block, Location.TARGET, insn).value
                    applyAssign(target, NativeScalarOperation("multiply", width, listOf(left, right)), block, insn)
                    return
                }
                // Snapshot BOTH inputs before either implicit destination changes.
                // This also handles imul rdx and memory operands addressed by rdx.
                val prefix = "mulInput${insn.address.toString(16)}"
                block.removeLastInsn()
                var part = 0
                fun add(target: Any, value: Any) {
                    block.addInsn(AssignInsn(insn.address, target, value, false, null).also { it.expansionIndex = part++ })
                }
                val inputA = NativeScalarLocal(prefix + "A", if (width == 4) "int" else "long")
                val inputB = NativeScalarLocal(prefix + "B", inputA.type)
                add(inputA, NativeScalarOperation("cast", width, listOf(left)))
                add(inputB, NativeScalarOperation("cast", width, listOf(right)))
                for ((register, operation) in listOf(high to if (insn.mnemonic == "imul") "signedHigh" else "unsignedHigh", low to "multiply")) {
                    val target = Register(register, block)
                    val value = NativeScalarOperation(operation, width, listOf(inputA, inputB))
                    block.setContainerValue(target, value)
                    add(target, value)
                }
                return
            }
        }

        var op0 = ""
        var op1 = ""

        if (opStrs.size == 1) {
            op0 = "rax"
            op1 = opStrs[0]
        } else {
            op0 = opStrs[0]
            op1 = opStrs[1]
        }

        val container = DynamicAsmOpExpression(op0, block, Location.TARGET, insn).value

        val value0 = DynamicAsmOpExpression(op0, block, Location.SOURCE, insn).value
        val value1 = DynamicAsmOpExpression(op1, block, Location.SOURCE, insn).value

        val items = mutableListOf<Any?>()
        items.add(value0)
        items.add(symbol)
        items.add(value1)

        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    // SSE 浮点异或: xorpd/xorps
    // 最常见用法: xorpd xmm1, xmm1 → 将寄存器清零 (等价于 double balance = 0.0)
    private fun handle_xor_float(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        val op0 = opStrs[0]
        // VEX 三操作数形式 (vpxor xmm0, xmm1, xmm1) 同样是清零惯用法,
        // 判据是两个源操作数相同, 与目标是不是其中之一无关。
        val op1 = if (opStrs.size >= 3) opStrs[2] else opStrs[1]
        val src0 = if (opStrs.size >= 3) opStrs[1] else opStrs[0]

        if (src0 == op1) {
            // xorpd reg, reg → reg = 0 (清零惯用法)
            val container = DynamicAsmOpExpression(op0, block, Location.TARGET, insn).value
            applyAssign(container, 0L, block, insn)
        } else {
            // 不同寄存器: 按位异或
            handle_binocular(block, insn, "^")
        }
    }

    // dataflow
    private fun handle_binocular(block: Block, insn: CsInsn, symbol: String) {
        val opStrs = getOpStrs(insn, block)

        // 两操作数形式 (addsd xmm0, xmm1) 是 dst = dst op src;
        // VEX 三操作数形式 (vaddsd xmm0, xmm1, xmm2) 是 dst = src1 op src2, 目标不参与运算。
        val target = opStrs[0]
        val op0 = if (opStrs.size >= 3) opStrs[1] else opStrs[0]
        val op1 = if (opStrs.size >= 3) opStrs[2] else opStrs[1]

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        var value0: Any? = DynamicAsmOpExpression(op0, block, Location.SOURCE, insn).value
        var value1: Any? = DynamicAsmOpExpression(op1, block, Location.SOURCE, insn).value

        // 浮点运算 (addsd/subsd/mulsd/divsd): 解析 Memory 操作数为实际浮点常量
        val isFloatOp = insn.mnemonic.endsWith("sd") || insn.mnemonic.endsWith("ss")
        if (isFloatOp) {
            value0 = resolveMemoryToDouble(value0, block)
            value1 = resolveMemoryToDouble(value1, block)
        }

        if (!isFloatOp) {
            value0 = heldScalar(block, op0, value0)
            value1 = heldScalar(block, op1, value1)
        }

        if (!isFloatOp && value1 is Number && io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(insn.opStr.substringBefore(',').trim()) == 4 &&
            NativeValueFlow.number(insn.opStr.substringAfterLast(',').trim()) in 0x80000000L..0xffffffffL)
            value1 = NativeValueFlow.number(insn.opStr.substringAfterLast(',').trim())!!.toInt()

        // x86_64 compressed OOP: shl/shr 操作作用于已解析的堆对象时，跳过该操作
        // 与 aarch64 的 lsl/lsr 压缩 klass 编码处理一致
        if ((symbol == "<<" || symbol == ">>") &&
            (value0 is InstanceInfo || value0 is ClassInstanceInfo ||
                value0 is io.vlinx.image.analyzer.ir0.variable.RetValue && value0.type in setOf("java.lang.Integer","java.lang.Long"))) {
            block.lastInsn()?.removable = true
            return
        }

        val rawTarget = insn.opStr.substringBefore(',').trim()
        // 目标寄存器在这里有来自回边的到达定义：它是循环变量，操作数用寄存器名，
        // 不能用一次遍历展开出来的值(那是进入循环前的初值)。
        val loopTarget = options.parseMethodInvoke && method.restoreConditionalValues &&
            nativeLoopScalars?.dependsOnLoop(insn.address, rawTarget) == true ||
            options.parseMethodInvoke && !isFloatOp && userFrame(insn.address) && loopCarriedRegister(insn.address, rawTarget)
        if (loopTarget &&
            io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(rawTarget) == 4 &&
            insn.mnemonic in setOf("add", "sub", "and", "or", "xor", "shl", "shr", "sar") &&
            value0 !is InstanceInfo && value1 !is InstanceInfo && value0 !is ClassInstanceInfo && value1 !is ClassInstanceInfo) {
            fun loopName(operand: String, value: Any?): Any? =
                if (NativeValueFlow.register(operand) != null && io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) == 4 &&
                    loopCarriedRegister(insn.address, operand)) NativeValueFlow.register(operand)!!.name else value
            applyAssign(container, NativeScalarOperation("integer:" + insn.mnemonic, 4,
                listOf(loopName(op0, value0), if (op1 == op0) loopName(op1, value1) else value1)), block, insn)
            return
        }

        // 操作数来自按比较条件证明过的 0/1 选择(setcc/cmovcc)，它是整数，
        // 对它的与、或、异或(比如 !flag 编译成 xor reg,1)同样按整数运算保留结构。
        val width = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(rawTarget)
        if (options.parseMethodInvoke && !isFloatOp && width in setOf(4, 8) &&
            insn.mnemonic in setOf("add", "sub", "and", "or", "xor") &&
            listOf(op0, op1).any { flagSelected(block, insn, it) } &&
            value0 !is InstanceInfo && value1 !is InstanceInfo && value0 !is ClassInstanceInfo && value1 !is ClassInstanceInfo) {
            applyAssign(container, NativeScalarOperation("integer:" + insn.mnemonic, width!!, listOf(value0, value1)), block, insn)
            return
        }

        // 64 位运算的两个操作数都是已证明的整数(或常量)时，同样建成类型化的 long 运算，
        // 取值当场固定；旧的文本表达式在寄存器被改写后再展开，会把运算重复算一遍。
        // 只要有一个操作数不是已证明的整数(比如堆基址、对象指针)就不碰，地址计算走原路。
        val provedScalar = { v: Any? -> hasBoundScalar(v) || v is Number || v != null && NativeValueFlow.number(v.toString()) != null }
        if (options.parseMethodInvoke && !isFloatOp && width == 8 &&
            insn.mnemonic in setOf("add", "sub", "and", "or", "xor", "shl", "shr", "sar") &&
            provedScalar(value0) && provedScalar(value1) && (hasBoundScalar(value0) || hasBoundScalar(value1))) {
            applyAssign(container, NativeScalarOperation("integer:" + insn.mnemonic, 8, listOf(value0, value1)), block, insn)
            return
        }

        // 常量折叠: 简化含零操作数的表达式
        val v0IsZero = (value0 is Long && value0 == 0L) || (value0 is Int && value0 == 0)
        val v1IsZero = (value1 is Long && value1 == 0L) || (value1 is Int && value1 == 0)
        if (v0IsZero) {
            when (symbol) {
                "+", "|", "^" -> { applyAssign(container, value1, block, insn); return }
                "*", "&", "<<", ">>" -> { applyAssign(container, 0L, block, insn); return }
            }
        }
        if (v1IsZero) {
            when (symbol) {
                "+", "-", "|", "^" -> { applyAssign(container, value0, block, insn); return }
                "*", "&" -> { applyAssign(container, 0L, block, insn); return }
            }
        }

        val items = mutableListOf<Any?>()
        items.add(value0)
        items.add(symbol)
        items.add(value1)

        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    //dataflow
    private fun handle_inc_dec(block: Block, insn: CsInsn, symbol: String) {
        val opStrs = getOpStrs(insn, block)

        val op0 = opStrs[0]
        val container = DynamicAsmOpExpression(op0, block, Location.TARGET, insn).value
        val value = DynamicAsmOpExpression(op0, block, Location.SOURCE, insn).value
        val items = mutableListOf<Any?>()
        items.add(value)
        items.add(symbol)
        items.add(1)

        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    private fun splitBlocks(currentBlockNode: BlockNode, currentIndex: Int, targetAddr: Long) {
        val targetIndex = method.getIndexOfAsmInsn(targetAddr)
        val address = method.getAsmInsnByIndex(currentIndex)!!.address
        val known = method.nativeApiBranches[address] ?: method.initializedReferenceBranches[address]
        if (known != null) {
            currentBlockNode.value.removeLastInsn()
            enterNewBlock(currentBlockNode, if (known) targetIndex else currentIndex + 1)
            return
        }
        enterNewBlock(currentBlockNode, currentIndex + 1)
        enterNewBlock(currentBlockNode, targetIndex)
    }

    private fun enterNewBlock(
        parent: BlockNode,
        subIndex: Int
    ) {
        if (subIndex < 0 || subIndex >= method.getAsmInsnsSize()) {
            return
        }

        val addr = method.getAsmInsnByIndex(subIndex)!!.address
        val existing = method.getBlockNode(addr)
        val sub = existing ?: BlockNode(Block(method, addr))
        sub.value.setVariableValues(parent.value)
        sub.value.setContainerValues(parent.value)

        method.putEdge(parent, sub)
        createCFG(sub, subIndex)
    }

    // dataflow
    private fun handle_movabs(block: Block, insn: CsInsn) {

        // movabs -> AssignInsn
        // target:　Variable
        // source: InstanceInfo OR Long

        val operands = getOperands(insn, block)
        val target = operands[0]
        val source = operands[1]

        handleHeapObjectAssign(target, source.opStr, block, insn)
    }

    private fun handleHeapObjectAssign(target: Operand, source: String, block: Block, insn: CsInsn) {
        val variable = block.createVariable(target)

        val value = NumberUtils.toLong(source)
        val heapDataInfo = block.method.binaryFile.getInstanceFromHeap(value)
        if (heapDataInfo != null) {
            block.setVariableValue(variable, heapDataInfo.value)
        } else {
            block.setVariableValue(variable, source.toString())
        }
        block.removeLastInsn()

        block.addInsn(
            AssignInsn(
                insn.address,
                variable, block.getVariableImmValue(variable, false), false, insn
            )
        )
    }

    private fun handle_jmp(block: Block, insn: CsInsn): Long {

        val opStrs = getOpStrs(insn, block)
        val targetAddr = calcTargetAddr(opStrs[0], block, insn)
        block.removeLastInsn()
        block.addInsn(JmpInsn(insn.address, targetAddr))
        return targetAddr
    }

    // controlflow
    private fun handle_jcc(block: Block, insn: CsInsn, index: Int): Long {

        // Alignment NOPs preserve flags and produce no IR0 statement.
        var previousIndex = index - 1
        while (block.method.getAsmInsnByIndex(previousIndex)?.mnemonic == "nop") previousIndex--
        val prevInstruction = block.method.getAsmInsnByIndex(previousIndex)
        if (prevInstruction == null) {
            block.removeLastInsn()
            return -1
        }

        // 判据是"这条指令会不会设置标志位"，不是它叫什么名字。
        // 漏掉 vucomisd 的后果很重：条件跳转被丢弃，整个块跟着丢，
        // 循环体和循环之后的代码全都进不了 CFG —— retirement 的循环体被清空就是这么来的。
        if (!FLAG_SETTING_COMMANDS.contains(prevInstruction.mnemonic)) {
            block.removeLastInsn()
            return -1
        }

        // 不是CmpInsn，虽然上一个语句是test或者cmp，但是被skip，所以不会形成CmpInsn，所以这里被移除
        if (block.previousInsn() !is CmpInsn) {
            block.removeLastInsn()
            return -1
        }

        val cmpInsn = block.previousInsn() as CmpInsn

        val opStrs = getOpStrs(insn, block)
        val targetAddr = calcTargetAddr(opStrs[0], block, insn)

        // 移除jcc basic这条
        block.removeLastInsn()
        val jccInsn = JccInsn(insn.address, insn.mnemonic, targetAddr)
        block.addInsn(jccInsn)

        jccToIf(block, jccInsn, cmpInsn)

        return targetAddr
    }

    // dataflow
    // lea只会在寄存器与立即数之间操作
    private fun handle_lea(block: Block, insn: CsInsn) {
        val rawTarget = insn.opStr.substringBefore(',').trim()
        if (options.parseMethodInvoke && method.restoreConditionalValues) {
            val scalar = conditionalValues?.nonCyclicValue(insn.address + insn.size, rawTarget)
            if (scalar != null && NativeConditionalValues.hasCall(scalar)) {
                applyAssign(Register(rawTarget, block), conditionalExpression(scalar), block, insn)
                return
            }
        }
        if (io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(rawTarget) == 4) {
            // A 32-bit LEA over a proved loop-carried scalar is integer affine
            // arithmetic. Parsing its brackets as a memory load loses the write.
            val memory = NativeValueFlow.memory(insn.opStr.substringAfter(','))
            val base = memory?.base?.let { if (it.matches(Regex("r(?:[89]|1[0-5])"))) it + "d" else "e" + it.drop(1) }
            if (options.parseMethodInvoke && method.restoreConditionalValues && memory != null && memory.index == null &&
                base != null && nativeLoopScalars?.dependsOnLoop(insn.address, base) == true) {
                val input = preserveLoopScalar(insn.address, base, DynamicAsmOpExpression(base, block, Location.SOURCE, insn).value)
                if (input != null && input !is InstanceInfo && input !is Memory) {
                    applyAssign(Register(rawTarget, block), NativeScalarOperation("integer:add", 4, listOf(input, memory.offset.toInt())), block, insn)
                    return
                }
            }
            val flow = conditionalFlow
            val scalar = flow?.let { io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow(it).value(insn.address + insn.size, rawTarget) }
            val atom = scalar?.atom
            val call = atom?.takeIf { it.alternatives.isEmpty() }?.let { a ->
                block.insns.filterIsInstance<CallInsn>().lastOrNull { it.addr == a.address }
            }
            if (call != null && io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile,call.target)?.returnType == "int") {
                call.retValue.type = "int"
                method.nativeScalarCalls.add(call.addr)
                val value = NativeScalarOperation("add",4,listOf(call.retValue,scalar!!.offset))
                applyAssign(Register(rawTarget,block),value,block,insn)
                return
            }
        }
        val opStrs = getOpStrs(insn, block)

        val target = opStrs[0]
        val source = opStrs[1]

        if (!dataRegisters.contains(target)) {
            throw AnalyzerException("Invalid lea insn: ${InsnUtils.insnToStr(insn)}")
        }

        val register = Register(target, block)
        var value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value

        val assignInsn = AssignInsn(insn.address, register, value, false, insn)
        block.setContainerValue(register, value)
        block.removeLastInsn()
        block.addInsn(assignInsn, assignInsn.removable)
    }

    private fun handle_ret(block: Block, insn: CsInsn) {
        block.removeLastInsn()
        block.addInsn(RetInsn(insn.address, insn.mnemonic, insn.opStr))
    }


    // dataflow
    private fun
            handle_mov(block: Block, insn: CsInsn) {

        val opStrs = getOpStrs(insn, block)

        val target = opStrs[0]
        // VEX 的三操作数搬运 (vmovsd xmm0, xmm1, xmm2): 目标取低位来自最后一个操作数,
        // 中间那个只提供高位。两操作数形式照旧。
        val source = opStrs[opStrs.size - 1]

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value

        if (container == null && target.contains(block.method.analyzer.biasRegister)) {
            block.lastInsn()!!.removable = true
            return
        }

        var value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value
        value = preserveLoopScalar(insn.address, insn.opStr.substringAfterLast(',').trim(), value)
        // 32 位寄存器间复制，源寄存器在循环里被改写过：拿一次遍历的值代表不了它，保留寄存器名。
        if (options.parseMethodInvoke && insn.mnemonic == "mov" && userFrame(insn.address) && !onCycle(insn.address) &&
            io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(target) == 4 &&
            io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(source) == 4 &&
            NativeValueFlow.register(source) != null && (value is NativeScalarOperation || value is Number || value != null && (NativeValueFlow.number(value.toString()) != null ||
                NativeValueFlow.register(value.toString())?.name == value.toString())) &&
            variesAcrossPaths(insn.address, source)) {
            value = NativeValueFlow.register(source)!!.name
        }

        // movsx/movzx 从 8/16 位通用寄存器取值：这是整数截断再扩展，对应 Java 的
        // (byte)/(short)/(char) 转换。引用不会放在 8/16 位子寄存器里。
        // setcc 生成的 0/1 不受截断影响，不包。
        val narrowTargetWidth = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(target)
        if (options.parseMethodInvoke && insn.mnemonic in setOf("movsx", "movzx") && narrowTargetWidth in setOf(4, 8)) {
            val narrow = subRegisterWidth(source)
            val flag = value is NativeScalarOperation && (value as NativeScalarOperation).operation.startsWith("flagSelect:")
            if (narrow != null && value != null && !flag && value !is InstanceInfo && value !is ClassInstanceInfo && value !is Memory) {
                val kind = when {
                    insn.mnemonic == "movsx" && narrow == 1 -> "byte"
                    insn.mnemonic == "movsx" -> "short"
                    narrow == 1 -> "ubyte"
                    else -> "char"
                }
                value = NativeScalarOperation("narrow:$kind", 4, listOf(heldScalar(block, source, value)))
                if (narrowTargetWidth == 8) value = NativeScalarOperation("cast", 8, listOf(value))
            }
        }

        val nativeMemory = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.memory(source)
        if (nativeMemory?.base == "r14" && nativeMemory.index == null && nativeMemory.bytes == 4) {
            method.initializedHeapReferences[nativeMemory.offset]?.let { reference ->
                block.method.binaryFile.getInstanceFromHeap(reference)?.value?.let { value = it }
            }
        }

        if (nativeMemory != null && nativeMemory.index == null && nativeMemory.bytes == 4) {
            val receiver = DynamicAsmOpExpression(nativeMemory.base, block, Location.SOURCE, insn).value
            val type = (receiver as? ClassInstanceInfo)?.name ?: (receiver as? InstanceInfo)?.className
            if (type in setOf("java.util.Calendar", "java.util.GregorianCalendar")) {
                io.vlinx.image.analyzer.ir1.analysis.NativeCalendarLayout.getters(method.binaryFile)[nativeMemory.offset]?.let { getter ->
                    value = NativeScalarOperation("getter:$getter", 4, listOf(receiver))
                }
            }
        }

        // 向量常量加载: vmovdqu xmm2, ymmword ptr [rip + X] → 整块 32 字节读出来。
        // 必须排在下面按单个 double 解析之前, 否则 32 字节的常量会被当成一个 double,
        // 后面三个元素静默丢掉。
        val sourceVectorWidth = vectorWidthOf(source)
        if (value is Memory && sourceVectorWidth != null) {
            readVectorConstant(value as Memory, sourceVectorWidth, block)?.let { value = it }
        }

        // 浮点内存加载: movsd/movss 从内存地址加载的 Memory 对象解析为实际 double/float 常量值
        // 例如 movsd xmm4, [rip+0x5e1eaf] → xmm4 = 100.0
        if (value is Memory && FLOAT_COMMANDS.contains(insn.mnemonic)) {
            // 单精度(movss/vmovss)只有 4 个字节，按 8 字节 double 去读就把后面 4 个字节也
            // 算进去了 —— parameter 里的 3.14f 实测被解成 0.0140625。宽度看指令。
            value = resolveMemoryToDouble(value as Memory, block, single = insn.mnemonic.endsWith("movss"))
        }

        // 向量常量写入数组: vmovdqu ymmword ptr [r9 + 8], xmm2 → 拆成逐元素赋值。
        // 切分宽度由目标数组的元素类型决定 (double[] 切 8 字节, int[] 切 4)，
        // 目标不是已知的数组就不拆 —— 宁可原样留着, 不猜。
        if (value is VectorConstant && vectorWidthOf(target) != null) {
            if (expandVectorStore(container, value as VectorConstant, block, insn)) return
        }

        // XMM 寄存器间拷贝 (movapd/movaps/movsd 等): 保持源寄存器名称，不展开为复杂表达式
        // 循环体中寄存器值每次迭代都变化，展开为第一次迭代的值是不正确的
        // 仅保留具体常量值 (Long/Double/Float/Int/Memory): 例如 xmm4 = 100.0 应保留常量
        if (FLOAT_REGISTERS.contains(source) && FLOAT_REGISTERS.contains(target)) {
            if (value !is Long && value !is Double && value !is Float && value !is Int
                && value !is Memory) {
                value = source
            }
        }

        // 如果 source 是栈变量 (如 [rsp+0x28] → Variable)，
        // 进一步展开：从 containerValues 中查找该栈变量之前被 mov 存储的值。
        // 但是: 如果栈变量的存储值是一个浮点寄存器 (xmm0-xmm15)，不展开。
        // 因为浮点寄存器可能在存储和加载之间被函数调用覆盖
        // (例如: call nextDouble → xmm0=goal; movsd [rsp+0x20],xmm0; call nextDouble → xmm0=interestRate;
        //  movsd xmm2,[rsp+0x20] → 应得到 sp_32=goal，不是当前 xmm0=interestRate)
        if (value is Variable) {
            val slotName = value.toString()
            val storedValue = block.getContainerValue(slotName)
            if (storedValue != null) {
                val storedStr = storedValue.toString()
                val isStackSlot = slotName.matches(Regex("sp_\\d+"))
                // 不展开栈变量到浮点寄存器: 浮点寄存器 (xmm0) 在多次函数调用间会被覆盖
                val floatOverwrite = isStackSlot && FLOAT_REGISTERS.contains(storedStr)
                // 同理，整数寄存器也会被覆盖: 存进栈槽之后寄存器又被写过，
                // 这个名字就不再代表当初存进去的那个值。典型是编译器保存/恢复参数:
                //   mov [rsp+0x24], edi   ← 存参数
                //   mov rdi, rax          ← rdi 改装调用的接收者
                //   call ...
                //   mov edi, [rsp+0x24]   ← 装回参数
                // 展开成 rdi 就成了 `rdi = rdi`，参数从此接到接收者对象上。
                // 只在同一个块里比：两次写入都是本块干的，地址先后才等于执行先后。
                val staleRegister = isStackSlot && dataRegisters.contains(storedStr) && run {
                    val storedAt = block.getLocalDefIp(slotName)
                    val regDefinedAt = block.getLocalDefIp(storedStr)
                    storedAt != null && regDefinedAt != null && regDefinedAt > storedAt
                }
                if (!floatOverwrite && !staleRegister) {
                    value = storedValue
                }
            }
        }

        // 32 位读取一个装着已证明整数值的寄存器(mov edi, ecx / movsxd rdi, edi)：
        // 取出寄存器里的类型化值，不留寄存器名，下面按宽度截断或扩展。
        if (insn.mnemonic in setOf("mov", "movsxd")) value = heldScalar(block, source, value)
        val boundIndex = Regex("arg(\\d+)").matchEntire(value.toString())?.groupValues?.get(1)?.toIntOrNull()
        val scalarValue = NativeScalarOperation.contains(value) || boundIndex?.let {
            method.entryParameterTypes.values.elementAtOrNull(it) == "long"
        } == true
        if (scalarValue || insn.address in nativeWideMultiplyConversions) {
            val width = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(target)
            if (insn.mnemonic == "movsxd") {
                value = NativeScalarOperation("cast", 8, listOf(NativeScalarOperation("cast", 4, listOf(value))))
            } else if (width == 4) {
                value = NativeScalarOperation("cast", 4, listOf(value))
            }
        }
        if (container is InstanceFieldInfo) {
            val arrayType = (container.instance as? ClassInstanceInfo)?.name ?: container.instance.className
            val memory = NativeValueFlow.memory(target)
            val offset = NativeValueFlow.number(container.fieldOffset.toString())
            if ((arrayType.startsWith("[L") || arrayType.startsWith("[[")) && memory?.bytes == 4 &&
                offset != null && offset >= 8 && (offset - 8) % 4 == 0L) {
                referenceConstants?.at(insn.address, source)?.let { value = it }
            }
        }
        val getterValue = value as? NativeScalarOperation
        var getterLeaf = getterValue
        while (getterLeaf?.operation == "cast") getterLeaf = getterLeaf.arguments.singleOrNull() as? NativeScalarOperation
        if (getterLeaf?.operation?.startsWith("getter:") == true) {
            val local = capturedScalars?.capture(insn.address, insn.opStr.substringBefore(',').trim())
            if (local != null) {
                applyAssign(container, local, block, insn)
                val copy = block.insns.removeLast()
                copy.expansionIndex = 1
                block.addInsn(AssignInsn(insn.address, local, getterValue, false, null))
                block.addInsn(copy)
                return
            }
        }
        applyAssign(container, value, block, insn)
    }

    private fun targetOpToVariable(opStr: String, block: Block) {
        if (opStr.contains("ptr")) {
            val pointerOperand = PointerOperand(opStr, block)
        } else if (dataRegisters.contains(opStr)) {
            val regOperand = RegOperand(opStr, block)
        } else {
            throw AnalyzerException("invalid target operand: $opStr")
        }

    }

    private fun operandToVariable(operand: Operand, block: Block) {


    }

    private fun regOperandToVariable(operand: RegOperand, block: Block) {

    }

    private fun pointerOperandToVariable(operand: PointerOperand, block: Block) {

    }

    private fun ptrToValue(ptr: String) {

    }

    private fun sourceOpToValue(opStr: String) {

    }


    // dataflow
    private fun handle_call(block: Block, insn: CsInsn) {
        if (insn.mnemonic == "call") {
            val target = NativeValueFlow.number(insn.opStr)
            if (target != null && io.vlinx.image.analyzer.ir1.analysis.NativeTailSafepoint.isPreservingStub(method.binaryFile.svmMapping().getMethodName(target))) {
                val required = setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13") + (0..15).map { "xmm$it" }
                val preserved = nativeArrayRegisterFlow?.preservedCalls?.get(insn.address).orEmpty()
                if (preserved.containsAll(required)) {
                    block.removeLastInsn()
                    return
                }
            }
        }


        if (!options.parseMethodInvoke) {
            return
        }

        val opStrs = getOpStrs(insn, block)

        // 尝试解析目标地址，支持间接调用 (call rax, call [rax+offset])
        val targetAddr: Long
        val value = if (insn.mnemonic != "call" && insn.address in method.nativeApiCalls) 0L
            else DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, insn).value
        if (NumberUtils.isValidLong(value)) {
            targetAddr = NumberUtils.toLong(value!!)
        } else {
            // 间接调用：尝试从 vtable 解析，无法解析则跳过
            val resolved = resolveVtableCall(block, insn)
            if (resolved != null) {
                targetAddr = resolved
            } else {
                return
            }
        }

        val map = LinkedHashMap<Parameter, Any?>()

        // Re-visiting a native call site must retain its return identity. Array
        // expressions and structured loop bodies can already refer to it.
        val call = CallInsn(
            insn.address,
            targetAddr,
            map,
            method.nativeCallReturnSequences.getOrPut(insn.address) { block.method.retSequence++ }
        )
        block.method.addRetValue(call.retValue)

        block.removeLastInsn()
        block.addInsn(call)

        val lifted = method.nativeApiCalls[insn.address]
        val result = if (lifted == null) block.lookupMethodInfoAndApplyResult(call) else {
            call.targetMethodName = lifted.name
            call.retValue.type = lifted.returnType
            call.retValue.arrayDescriptor = lifted.arrayDescriptor
            lifted.operands.forEachIndexed { index, operand ->
                val parsed = block.parseOperand(operand)
                call.paramMap[Parameter(parsed, block)] = if(index in lifted.constantOperands) lifted.constantOperands.getValue(index) else if (index in lifted.booleanArguments) {
                    when (NativeValueFlow.number(operand)) { 0L -> "false"; 1L -> "true"; else -> error("Unproved boolean operand") }
                } else if((index in lifted.registerOperands || lifted.name in setOf("java.lang.Integer.valueOf","java.lang.Long.valueOf")) && NativeValueFlow.register(operand)!=null) {
                    Register(operand,block)
                } else DynamicAsmOpExpression(operand, block, Location.SOURCE, insn).value
            }
            true
        }

        if (lifted == null) applyConcatRecipe(block, insn, call)

        if (insn.mnemonic == "call" && insn.address in nativeArrayRegisterFlow?.terminatingCalls.orEmpty()) {
            call.retValue.type = "void"
            return
        }

        if (insn.address in method.nativeStringEquals) call.retValue.type = "int"

        // The allocation stub returns the array described by its actual hub argument.
        // Its erased runtime signature alone cannot describe subsequent row loads.
        if (call.getMethodName().substringBefore('(') ==
            "com.oracle.svm.core.graal.snippets.SubstrateAllocationSnippets.newMultiArrayStub") {
            val hub = call.paramMap.values.firstOrNull() as? ClassInstanceInfo
            if (hub != null && hub.name.startsWith("[")) {
                call.retValue.arrayDescriptor = hub.name
                call.retValue.type = io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(hub.name)
            }
        }

        if (lifted?.resultBindings != null) {
            for ((part, update) in lifted.intUpdates.entries.withIndex()) {
                val target=Register(update.key,block)
                val value=NativeScalarOperation("add",4,listOf(target,update.value))
                block.setContainerValue(target,value)
                block.addInsn(AssignInsn(call.addr,target,value,false,null).also{it.expansionIndex=part+1},false)
            }
            for ((part, binding) in lifted.resultBindings.withIndex()) {
                val target = DynamicAsmOpExpression(binding.operand, block, Location.TARGET, insn).value
                require(target is Container) { "Invalid proved result binding: ${binding.operand}" }
                val boundValue = if (binding.arrayLength) NativeScalarOperation("arrayLength",4,listOf(call.retValue)) else call.retValue
                block.setContainerValue(target,boundValue)
                block.addInsn(AssignInsn(call.addr,target,boundValue,false,null).also { it.expansionIndex=part+1+lifted.intUpdates.size },false)
            }
            return
        }

        if (result || call.retValue.arrayDescriptor != null) {
            // 已知方法返回值类型：根据类型决定赋值到rax还是xmm0
            if (call.retValue.type.lowercase() == "double" || call.retValue.type.lowercase() == "float") {
                val variable = block.createVariable(block.parseOperand("xmm0"))
                block.setVariableValue(variable, call.retValue)
                block.setContainerValueByName("xmm0", call.retValue)
                val retAssign = AssignInsn(
                    call.addr + 1,
                    variable,
                    call.retValue,
                    false,
                    null
                )
                retAssign.retAssign = true
                block.addInsn(
                    retAssign, false
                )
            } else if (call.retValue.type.lowercase() != "void") {
                val variable = block.createVariable(block.parseOperand(this.retRegister))
                block.setVariableValue(variable, call.retValue)
                block.setContainerValueByName(this.retRegister, call.retValue)
                val retAssign = AssignInsn(
                    call.addr + 1,
                    variable,
                    call.retValue,
                    false,
                    null
                )
                retAssign.retAssign = true
                block.addInsn(
                    retAssign, false
                )
            }
        } else {
            // 未知方法返回值类型：同时赋值给rax和xmm0，
            // 因为编译器在调用后一定会重新赋值这两个寄存器，所以多余的赋值会被后续的冗余赋值消除移除
            var variable = block.createVariable(block.parseOperand(this.retRegister))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValueByName(this.retRegister, call.retValue)
            val retAssign1 = AssignInsn(
                call.addr + 1,
                variable,
                call.retValue,
                false,
                null
            )
            retAssign1.retAssign = true
            block.addInsn(
                retAssign1, false
            )

            variable = block.createVariable(block.parseOperand("xmm0"))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValueByName("xmm0", call.retValue)
            val retAssign2 = AssignInsn(
                call.addr + 2,
                variable,
                call.retValue,
                false,
                null
            )
            retAssign2.retAssign = true
            block.addInsn(
                retAssign2, false
            )
        }

        // 清除浮点寄存器的containerValues。
        // System V AMD64 ABI 里 xmm0-15 全是 caller-saved，调用之后值不确定。
        // 上面刚绑定过返回值的 xmm0 要留着，其余一律清掉 —— 不清的话，
        // 调用前某条清零指令(如 vpxor xmm0, xmm0, xmm0)留下的 0 会被当成调用的返回值，
        // 表现是 nextDouble() 的结果变成 sp_32 = 0。
        // AVX 的零初始化惯用法正好用 xmm0，所以这个洞在 SSE 样本上一直没露头。
        val boundFloatRet = block.getContainerValue("xmm0") === call.retValue
        for (reg in FLOAT_REGISTERS) {
            if (reg == "xmm0" && boundFloatRet) continue
            block.setContainerValueByName(reg, null)
        }

        // 清除caller-saved参数寄存器的containerValues。
        // System V AMD64 ABI规定：rdi, rsi, rdx, rcx, r8, r9 是caller-saved寄存器，
        // 函数调用后其值不确定。如果不清除，后续call会错误地使用前一次call设置的
        // stale寄存器值作为参数（例如：writeln("yixuan")后，rsi仍为"yixuan"，
        // 导致下一个getFields()错误地多出一个"yixuan"参数）。
        // rax已被设置为RetValue，无需额外处理。
        val callerSavedParamRegs = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
        for (reg in callerSavedParamRegs) {
            block.setContainerValueByName(reg, null)
        }
    }


    // controlflow
    private val conditionalFlow by lazy {
        NativeValueFlow.create((0 until method.getAsmInsnsSize()).mapNotNull { index ->
            method.getAsmInsnByIndex(index)?.let { NativeValueFlow.Instruction(it.address, it.size.toInt(), it.mnemonic, it.opStr) }
        })
    }
    private val referenceConstants by lazy { conditionalFlow?.let {
        io.vlinx.image.analyzer.ir1.analysis.NativeReferenceConstant(method.binaryFile, it)
    } }
    private fun repeatedStringValue(): Boolean {
        val calls = (0 until method.getAsmInsnsSize()).mapNotNull { method.getAsmInsnByIndex(it) }
            .filter { i -> i.mnemonic == "call" && NativeValueFlow.number(i.opStr)?.let {
                method.binaryFile.svmMapping().getMethodName(it)
            }?.substringBefore('(') == "java.lang.String.hashCode" }.map { it.address }.toSet()
        if (calls.size < 2) return false
        val flow = conditionalFlow ?: return false
        return io.vlinx.image.analyzer.ir1.analysis.NativeRepeatedValue.pair(flow, calls, "rdi") != null
    }

    private fun integerIntrinsic(at: Long): Boolean {
        val i = nativeArrayRegisterFlow?.instructions?.get(at) ?: return false
        val target = NativeValueFlow.number(i.args[0]) ?: return false
        return method.binaryFile.svmMapping().getMethodName(target)?.substringBefore('(') ==
            "com.oracle.svm.graal.stubs.SVMIntrinsicStubsGen.arrayRegionEqualsS1S1" ||
            io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile, target)?.returnType == "int"
    }
    private val conditionalValues by lazy { nativeArrayRegisterFlow?.let { NativeConditionalValues(it, ::integerIntrinsic, method.javaMain) } }
    private val conditionalSelects = linkedMapOf<NativeConditionalValues.Value.Select, NativeScalarLocal>()
    private val conditionalCalls = linkedSetOf<Long>()
    private val conditionalDivisions = linkedMapOf<NativeConditionalValues.Value.Division, NativeScalarLocal>()
    private val conditionalJoins = linkedMapOf<NativeConditionalValues.Value.Join, NativeScalarLocal>()
    private fun conditionalExpression(value: NativeConditionalValues.Value): Any = when(value) {
        is NativeConditionalValues.Value.Constant -> value.value
        is NativeConditionalValues.Value.WideConstant -> "${value.value}L"
        is NativeConditionalValues.Value.Division -> conditionalDivisions.getOrPut(value) {
            NativeScalarLocal("native${if (value.remainder) "Remainder" else "Quotient"}${value.address.toString(16)}", "int")
        }
        is NativeConditionalValues.Value.ArgumentLength -> NativeScalarOperation("argumentLength", 4, emptyList())
        is NativeConditionalValues.Value.Operation -> NativeScalarOperation("integer:" + value.operation, value.bytes, value.arguments.map(::conditionalExpression))
        is NativeConditionalValues.Value.Call -> {
            conditionalCalls.add(value.address)
            method.nativeScalarCalls.add(value.address)
            NativeScalarLocal("nativeResult${value.address.toString(16)}", "int")
        }
        is NativeConditionalValues.Value.Join -> conditionalJoins.getOrPut(value) {
            NativeScalarLocal("nativeJoin${value.definitions.keys.sorted().joinToString("_") { it.toString(16) }}", if (value.bytes == 8) "long" else "int")
        }
        is NativeConditionalValues.Value.Select -> conditionalSelects.getOrPut(value) {
            NativeScalarLocal("nativeSelect${value.address.toString(16)}", "int")
        }
    }
    private val loopCallJoins by lazy { conditionalFlow?.let { flow ->
        io.vlinx.image.analyzer.ir1.analysis.NativeLoopCallJoins(flow) { at ->
            flow.instructions[at]?.args?.firstOrNull()?.let(NativeValueFlow::number)?.let { target ->
                io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile,target)?.returnType == "int"
            } == true
        }
    } }
    private val capturedScalars by lazy {
        val unused = hashMapOf<Pair<Long, String>, Boolean>()
        conditionalFlow?.let { flow -> io.vlinx.image.analyzer.ir1.analysis.NativeCapturedScalars(flow,
            callInputs = { target -> io.vlinx.image.analyzer.ir1.analysis.NativeCallInputs.registers(method, target) },
            unusedCallInput = { target, register -> unused.getOrPut(target to register) {
                io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method.binaryFile, target, true)?.let {
                    io.vlinx.image.analyzer.ir1.analysis.NativeEntryUnused.prove(it, register)
                } == true
            } }) }
    }
    internal fun nativeLoopOperand(at: Long, operand: String): Any? {
        if (!options.parseMethodInvoke) return null
        if (method.entryParameterTypes.isNotEmpty() && io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) == 4) {
            val flow = nativeArrayRegisterFlow
            val origin = flow?.let { io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.origin(it, at, operand, 4) }
                as? NativeValueFlow.Location.Register
            if (origin != null && method.entryParameterTypes[origin.name] == "int") {
                return "arg${method.entryParameterTypes.keys.indexOf(origin.name)}"
            }
        }
        val reg = NativeValueFlow.register(operand)?.name ?: return null
        // 64 位操作数按 64 位查：换成低 32 位的名字去查，会把 long 值截成 int。
        if (operand.trim() == reg && io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) == 8 &&
            nativeArrayRegisterFlow?.reaching(at, NativeValueFlow.Location.Register(reg))?.all { at2 ->
                at2 != Long.MIN_VALUE && nativeArrayRegisterFlow!!.instructions[at2]?.let { i ->
                    io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(i.args.firstOrNull().orEmpty()) == 8 && i.op != "call" && i.op != "lea"
                } == true
            } == true) {
            val wide = conditionalValues?.nonCyclicValue(at, operand)
            // Java 的 int→long 一律是符号扩展；32 位值零扩展成 64 位只出现在运行时代码
            // (比如数组分配大小 长度<<2+15&-8)，这类值不按 Java long 还原。
            fun zeroExtended(v: NativeConditionalValues.Value): Boolean = when (v) {
                is NativeConditionalValues.Value.Operation -> v.operation == "unsignedWiden" &&
                    v.arguments.singleOrNull() !is NativeConditionalValues.Value.Constant || v.arguments.any(::zeroExtended)
                is NativeConditionalValues.Value.Join -> v.definitions.values.any(::zeroExtended)
                else -> false
            }
            if (wide != null && NativeConditionalValues.hasCall(wide) && !zeroExtended(wide)) return conditionalExpression(wide)
        }
        val low = if (reg in setOf("rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp")) "e" + reg.drop(1)
            else if (reg.matches(Regex("r(?:[89]|1[0-5])"))) reg + "d" else return null
        return conditionalRead(at, low) ?: capturedScalars?.value(at,low) ?: method.nativeArrayLength(at,low) ?: loopCallJoins?.value(at,low)?.let(::conditionalExpression)
    }
    private fun conditionalRead(at: Long, operand: String): Any? {
        if (!method.restoreConditionalValues) return if (options.parseMethodInvoke) loopCallJoins?.value(at,operand)?.let(::conditionalExpression) else null
        val value = conditionalValues?.nonCyclicValue(at, operand)
            ?: return loopCallJoins?.value(at, operand)?.let(::conditionalExpression)
        return if (NativeConditionalValues.hasSelect(value) || NativeConditionalValues.hasJoin(value) || value is NativeConditionalValues.Value.ArgumentLength) conditionalExpression(value) else null
    }
    private fun materializeConditionalJoins() {
        val assignments = linkedMapOf<Long, MutableList<Pair<NativeScalarLocal, Any>>>()
        val seen = HashSet<NativeConditionalValues.Value>()
        fun emit(value: NativeConditionalValues.Value) {
            if (!seen.add(value)) return
            when (value) {
                is NativeConditionalValues.Value.Join -> {
                    val local = conditionalExpression(value) as NativeScalarLocal
                    for ((at, source) in value.definitions) {
                        val expression = conditionalExpression(source)
                        emit(source)
                        assignments.getOrPut(at) { arrayListOf() }.add(local to expression)
                    }
                }
                is NativeConditionalValues.Value.Operation -> value.arguments.forEach(::emit)
                is NativeConditionalValues.Value.Division -> {
                    val local = conditionalExpression(value) as NativeScalarLocal
                    val sources = listOf(value.numerator, value.divisor)
                    val parts = sources.map(::conditionalExpression)
                    sources.forEach(::emit)
                    assignments.getOrPut(value.address) { arrayListOf() }.add(local to
                        NativeScalarOperation(if (value.remainder) "integer:irem" else "integer:idiv", 4, parts))
                }
                is NativeConditionalValues.Value.Select -> {
                    val local = conditionalExpression(value) as NativeScalarLocal
                    val sources = listOf(value.left, value.right, value.yes, value.no)
                    val parts = sources.map(::conditionalExpression)
                    sources.forEach(::emit)
                    assignments.getOrPut(value.address) { arrayListOf() }.add(local to
                        NativeScalarOperation(value.comparison?.let { "integerSelect:$it" } ?: if(value.equal) "selectEqual" else "selectNotEqual", 4, parts))
                }
                else -> Unit
            }
        }
        (conditionalJoins.keys.toList() + conditionalSelects.keys.toList() + conditionalDivisions.keys.toList()).forEach(::emit)
        for (node in method.getBlockNodes()) {
            val original = node.value.insns.toList()
            for (i in original) {
                val writes = assignments[i.addr].orEmpty().toMutableList()
                if (i is CallInsn && i.addr in conditionalCalls) {
                    i.retValue.type = "int"
                    // Peeled and loop copies share a native address, but each call
                    // owns its return object. Do not accumulate another copy's result.
                    writes.add(0, NativeScalarLocal("nativeResult${i.addr.toString(16)}", "int") to i.retValue)
                }
                if (writes.isEmpty()) continue
                if (i.expansionIndex != 0) continue
                val index = node.value.insns.indexOf(i)
                val (evaluations, bindings) = writes.partition { (_, value) ->
                    value is NativeScalarOperation && value.operation in setOf("integer:idiv", "integer:irem")
                }
                // The native quotient assignment already refers to its captured
                // value. Evaluate division here, before that use and any later
                // side effect; arithmetic exceptions must not move to a print.
                node.value.insns.addAll(index + 1, bindings.mapIndexed { part, (local, value) ->
                    AssignInsn(i.addr, local, value, false, null).also { it.expansionIndex = part + 1 }
                })
                node.value.insns.addAll(index, evaluations.mapIndexed { part, (local, value) ->
                    AssignInsn(i.addr, local, value, false, null).also { it.expansionIndex = bindings.size + part + 1 }
                })
            }
        }
    }

    private fun nativeIntegerReturn(before: Long, operand: String): Any? {
        if (!method.restoreConditionalValues) return null
        if (io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) != 4) return null
        val flow = conditionalFlow ?: return null
        val scalar = io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow(flow).value(before, operand) ?: return null
        if (scalar.offset != 0 || scalar.atom == null || scalar.atom.alternatives.isNotEmpty()) return null
        val at = scalar.atom.address
        if (flow.instructions[at]?.op != "call") return null
        return method.getBlockNodes().asSequence().flatMap { it.value.insns.asSequence() }.filterIsInstance<CallInsn>()
            .firstOrNull { it.addr == at && (it.retValue.type == "int" ||
                io.vlinx.image.analyzer.codegen.PlatformReturnType.of(it.getMethodName()) == "int") }?.retValue
    }

    private fun repairNativeIntegerComparisons() {
        if (!method.restoreConditionalValues) return
        for (node in method.getBlockNodes()) for (i in node.value.insns.filterIsInstance<IfInsn>()) {
            val cmp = i.cmpInsn?.oriInsn ?: continue
            val operands = cmp.opStr.split(',').map { it.trim() }
            if (operands.size != 2) continue
            val first = nativeIntegerReturn(cmp.address, operands[0])
            val second = nativeIntegerReturn(cmp.address, operands[1])
            if (cmp.mnemonic == "test" && operands[0] == operands[1] && first != null) {
                i.leftStmt = first; i.rightStmt = 0; i.leftValue = first; i.rightValue = 0
            } else if (cmp.mnemonic == "cmp") {
                if (first != null) { i.leftStmt = first; i.leftValue = first }
                if (second != null) { i.rightStmt = second; i.rightValue = second }
            }
        }
    }

    private val nativeLoopScalars by lazy {
        io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)?.let {
            io.vlinx.image.analyzer.ir1.analysis.NativeLoopCarriedScalar(it)
        }
    }

    internal fun preserveTypedLoopScalar(before: Long, operand: String, value: Any?): Any? {
        if (!method.restoreConditionalValues || value !is NativeScalarOperation || value.bytes != 4) return value
        val register = NativeValueFlow.register(operand)?.name ?: return value
        val low = if (register in setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp")) "e" + register.drop(1)
            else if (register.matches(Regex("r(?:[89]|1[0-5])"))) register + "d" else return value
        // A typed expression inherited from the first traversal is no more
        // invariant than a folded constant when native definitions are cyclic.
        return if (nativeLoopScalars?.dependsOnLoop(before, low) == true) register else value
    }

    private fun preserveLoopScalar(before: Long, operand: String, value: Any?): Any? {
        if (!options.parseMethodInvoke || io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operand) != 4) return value
        val constant = value is Number || (value is io.vlinx.image.analyzer.ir0.analysis.data.Expression && value.isArithmetic() &&
            value.toString().none { it.isLetter() || it == '_' })
        val spillAlias = value is io.vlinx.image.analyzer.ir0.analysis.data.Variable || value.toString().matches(Regex("sp_\\d+"))
        if ((!constant && !spillAlias) || nativeLoopScalars?.dependsOnLoop(before, operand) != true) return value
        val location = NativeValueFlow.register(operand)?.name ?: NativeValueFlow.stack(operand)?.let { "sp_${it.offset}" } ?: return value
        // A container already naming this slot carries its defining block and
        // lazy value binding. Stringifying it loses that lifetime and leaves a
        // detached reference after register-copy elimination.
        return if (location == value.toString()) value else location
    }

    /** 指令属于用户代码：不在内联栈里，或最内层帧与方法本身同属一个类(内联的是用户自己的方法)。
     * 内联进来的 JDK 代码保持原有处理，交给后面的运行时噪声识别。 */
    private fun userFrame(address: Long): Boolean {
        val stack = method.getInlineStackAt(address) ?: return true
        return stack.first().className == stack.last().className
    }

    /** 指令位于原生控制流的某个环上(从它出发能回到它自己)。 */
    private val cycleMemo = HashMap<Long, Boolean>()
    private fun onCycle(address: Long): Boolean = cycleMemo.getOrPut(address) {
        val flow = nativeArrayRegisterFlow ?: return@getOrPut true
        val seen = HashSet<Long>()
        val todo = ArrayDeque(flow.successors[address].orEmpty())
        while (todo.isNotEmpty()) {
            val at = todo.removeLast()
            if (at == address) return@getOrPut true
            if (seen.add(at)) todo.addAll(flow.successors[at].orEmpty())
        }
        false
    }

    /** 寄存器在此处有多个到达定义，且其中一个位于环上：一次路径遍历展开出来的值
     * 代表不了它(不同路径、不同迭代的值不同)。比 [loopCarriedRegister] 宽。 */
    private fun variesAcrossPaths(before: Long, operand: String): Boolean {
        val flow = nativeArrayRegisterFlow ?: return false
        val register = NativeValueFlow.register(operand) ?: return false
        val definitions = flow.reaching(before, register).filter { it != Long.MIN_VALUE }
        return definitions.size >= 2 && definitions.any(::onCycle)
    }

    /** 原生控制流的回边(深度优先遍历中指向栈上结点的边)。 */
    private val nativeBackEdges: Set<Pair<Long, Long>> by lazy {
        val flow = nativeArrayRegisterFlow ?: return@lazy emptySet()
        val result = HashSet<Pair<Long, Long>>()
        val state = HashMap<Long, Int>()   // 1 = 在栈上, 2 = 已完成
        for (root in flow.instructions.keys.sorted()) {
            if (state.containsKey(root)) continue
            val stack = ArrayDeque<Pair<Long, Iterator<Long>>>()
            state[root] = 1; stack.addLast(root to flow.successors[root].orEmpty().iterator())
            while (stack.isNotEmpty()) {
                val (node, it) = stack.last()
                if (it.hasNext()) {
                    val next = it.next()
                    when (state[next]) {
                        null -> { state[next] = 1; stack.addLast(next to flow.successors[next].orEmpty().iterator()) }
                        1 -> result.add(node to next)
                        else -> {}
                    }
                } else { state[node] = 2; stack.removeLast() }
            }
        }
        result
    }

    /**
     * 寄存器在此处是循环携带的值：某个到达定义只能经过回边才到得了这里，
     * 也就是上一轮迭代留下的值。每轮开头重新赋值的临时寄存器不算。
     */
    private val loopCarriedMemo = HashMap<Pair<Long, String>, Boolean>()
    private fun loopCarriedRegister(before: Long, operand: String): Boolean {
        val flow = nativeArrayRegisterFlow ?: return false
        val register = NativeValueFlow.register(operand) ?: return false
        return loopCarriedMemo.getOrPut(before to register.name) {
            val definitions = flow.reaching(before, register).filter { it != Long.MIN_VALUE }
            if (definitions.size < 2) return@getOrPut false
            definitions.any { definition ->
                // 从定义出发，只走非回边、且值没被覆盖，能不能到达这里
                val seen = HashSet<Long>()
                val todo = ArrayDeque(flow.successors[definition].orEmpty().filter { (definition to it) !in nativeBackEdges })
                var direct = false
                while (todo.isNotEmpty() && !direct) {
                    val at = todo.removeLast()
                    if (!seen.add(at)) continue
                    if (definition !in flow.reaching(at, register)) continue
                    if (at == before) { direct = true; break }
                    todo.addAll(flow.successors[at].orEmpty().filter { (at to it) !in nativeBackEdges })
                }
                !direct
            }
        }
    }

    /**
     * 外联的字符串拼接助手按拼接配方特化，配方写在 SVM 记录的方法名里：
     * `c.String(IAIAI)` 即 int、引用、int、引用、int 五个实参。字母沿用 JVM
     * 描述符（A 为引用）。实参按 Java 调用约定依次在 rdi、rsi、rdx、rcx、r8、r9。
     * 按配方逐个读取，比从被调方推断读取集合更准：助手体内自带字面量，
     * 可能根本不读字面量参数所在的寄存器。浮点实参或超过 6 个实参不处理。
     */
    private fun applyConcatRecipe(block: Block, insn: CsInsn, call: CallInsn) {
        if (!method.restoreConditionalValues) return
        val info = method.binaryFile.svmMapping().getMethodInfo(call.target) ?: return
        if (info.className != "com.oracle.svm.enterprise.core.sboutlining.c") return
        val recipe = Regex("String\\(([AIJCZBS]+)\\)").matchEntire(info.methodName)?.groupValues?.get(1) ?: return
        val registers = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9")
        if (recipe.length > registers.size) return
        val low = mapOf("rdi" to "edi", "rsi" to "esi", "rdx" to "edx", "rcx" to "ecx", "r8" to "r8d", "r9" to "r9d")
        val values = ArrayList<Pair<Parameter, Any?>>()
        for ((index, letter) in recipe.withIndex()) {
            val register = registers[index]
            val operand = if (letter == 'A' || letter == 'J') register else low.getValue(register)
            val raw = heldScalar(block, operand, DynamicAsmOpExpression(operand, block, Location.SOURCE, insn).value) ?: return
            // 到达定义里有一条来自回边(循环里改过的值)，一次遍历拿到的常量代表不了它，
            // 保留寄存器身份，交给循环变量命名。
            val cyclic = letter != 'A' && (variesAcrossPaths(insn.address, operand) || conditionalValues?.let {
                it.value(insn.address, operand) != null && it.nonCyclicValue(insn.address, operand) == null
            } == true)
            val value = if (letter == 'A' || letter == 'J') raw
                else if (cyclic) NativeValueFlow.register(operand)?.name ?: return
                else preserveLoopScalar(insn.address, operand, raw)
            val parameter = Parameter(block.parseOperand(register), block)
            parameter.type = when (letter) {
                'A' -> "java.lang.Object"; 'J' -> "long"; 'Z' -> "boolean"; 'C' -> "char"
                'B' -> "byte"; 'S' -> "short"; else -> "int"
            }
            values += parameter to when (letter) {
                'Z' -> when (value.toString()) { "0" -> "false"; "1" -> "true"; "true", "false" -> value
                    else -> NativeScalarOperation("nonZero", 4, listOf(value)) }
                'C' -> NativeValueFlow.number(value.toString())?.let { code ->
                    if (code in 0x20L..0x7eL && code != '\''.code.toLong() && code != '\\'.code.toLong()) "'${code.toInt().toChar()}'" else "(char) $code"
                } ?: NativeScalarOperation("charCast", 4, listOf(value))
                else -> value
            }
        }
        call.paramMap.clear()
        for ((parameter, value) in values) call.paramMap[parameter] = value
        call.retValue.type = "java.lang.String"
    }

    private fun integerCompareImmediate(insn: CsInsn): Int? {
        // 32 位比较的立即数落在 0x80000000..0xffffffff：若是压缩引用，对应的堆偏移
        // 至少 2GB(不移位的最坏情况)。镜像堆比这小，它就只能是负的 int。
        if (options.parseMethodInvoke && insn.mnemonic in setOf("cmp", "test") &&
            method.binaryFile.svmHeapSize in 1 until 0x80000000L) {
            val operands = insn.opStr.split(',').map(String::trim)
            if (operands.size == 2 && io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(operands[0]) == 4)
                // 0x80000000(Integer.MIN_VALUE)留给除法溢出保护的既有识别
                NativeValueFlow.number(operands[1])?.takeIf { it in 0x80000001L..0xffffffffL }?.let { return it.toInt() }
        }
        if (!method.restoreConditionalValues || insn.mnemonic !in setOf("cmp", "test")) return null
        val raw = insn.opStr.split(',').map(String::trim)
        if (raw.size != 2 || io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(raw[0]) != 4) return null
        // A 32-bit scalar whose reaching definition is cyclic integer
        // arithmetic (add/xor/imul... around a back edge) is an int, never a
        // compressed heap reference, so its immediate is a signed int too.
        val loopScalar = nativeLoopScalars?.dependsOnLoop(insn.address, raw[0]) == true
        if (!loopScalar) {
            val scalar = conditionalValues?.nonCyclicValue(insn.address, raw[0]) ?: return null
            if (!NativeConditionalValues.hasCall(scalar)) return null
        }
        // Small immediates can be compressed heap references already lifted to
        // objects. Only normalize a zero-extended negative int encoding here.
        return NativeValueFlow.number(raw[1])?.takeIf { it in 0x80000000L..0xffffffffL }?.toInt()
    }

    private fun handle_cmp(block: Block, insn: CsInsn) {

        val opStrs = getOpStrs(insn, block)

        val op0 = opStrs[0]
        val op1 = opStrs[1]

        val value0: Any?
        val value1: Any?

        // ucomisd/ucomiss: 浮点比较指令使用寄存器变量名而非展开的容器值。
        // DynamicAsmOpExpression 会沿容器值链展开，导致 xmm2 被解析为 stale 的 xmm0，
        // 而实际比较应使用当前寄存器名（如 sp_32 对应的变量）。
        val isFloatCmp = FLOAT_CMP_COMMANDS.contains(insn.mnemonic)
        if (isFloatCmp && FLOAT_REGISTERS.contains(op0)) {
            // 对于 XMM 操作数，直接使用寄存器名或其直接栈变量引用
            val cv0 = block.getContainerValue(Register(op0, block).toString())
            value0 = if (cv0 is Variable) cv0 else op0
        } else {
            value0 = nativeIntegerReturn(insn.address, op0) ?: preserveLoopScalar(insn.address, insn.opStr.substringBefore(',').trim(), DynamicAsmOpExpression(op0, block, Location.SOURCE, insn).value)
        }
        if (isFloatCmp && FLOAT_REGISTERS.contains(op1)) {
            val cv1 = block.getContainerValue(Register(op1, block).toString())
            value1 = if (cv1 is Variable) cv1 else if (cv1 is Long && cv1 == 0L) 0L
                      else if (cv1 is Int && cv1 == 0) 0 else op1
        } else {
            value1 = nativeIntegerReturn(insn.address, op1) ?: preserveLoopScalar(insn.address, insn.opStr.substringAfterLast(',').trim(), DynamicAsmOpExpression(op1, block, Location.SOURCE, insn).value)
        }

        if (!isFloatCmp && insn.mnemonic in setOf("cmp", "test")) {
            val width = io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(op0)
                ?: NativeValueFlow.memory(op0)?.bytes ?: io.vlinx.image.analyzer.ir1.analysis.NativeScalarEntry.width(op1)
                ?: NativeValueFlow.memory(op1)?.bytes
            lastFlagCompare = if (width in setOf(4, 8)) FlagCompare(insn.address, insn.mnemonic, width!!,
                conditionalRead(insn.address, op0) ?: heldScalar(block, op0, value0),
                integerCompareImmediate(insn) ?: conditionalRead(insn.address, op1) ?: heldScalar(block, op1, value1)) else null
        }
        block.removeLastInsn()
        block.addInsn(
            CmpInsn(
                insn.address,
                insn.mnemonic,
                conditionalRead(insn.address, op0) ?: value0,
                integerCompareImmediate(insn) ?: conditionalRead(insn.address, op1) ?: value1,
                conditionalRead(insn.address, op0) ?: value0,
                integerCompareImmediate(insn) ?: conditionalRead(insn.address, op1) ?: value1,
                insn
            )
        )
    }

    /**
     * 处理 lock cmpxchg 指令：CAS原子比较交换
     * cmpxchg 隐式比较 rax 与目标操作数，并设置 ZF 标志位
     * 语义：if (rax == dest) { dest = src; ZF=1 } else { rax = dest; ZF=0 }
     * 为 CFG 构建创建 CmpInsn，使后续 je/jne 能正确分割 block
     */
    private fun handle_lock_cmpxchg(block: Block, insn: CsInsn) {
        val raxValue = block.getContainerValue("rax") ?: "rax"
        var destValue: Any? = raxValue
        try {
            val opStrs = getOpStrs(insn, block)
            destValue = DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, insn).value
        } catch (_: Exception) {
            // r14偏移内存操作数解析可能失败，使用fallback
        }

        block.removeLastInsn()
        block.addInsn(
            CmpInsn(
                insn.address,
                "cmp",
                raxValue,
                destValue,
                raxValue,
                destValue,
                insn
            )
        )
    }

    private fun getOperands(insn: CsInsn, block: Block): List<Operand> {

        val operands = ArrayList<Operand>()
        val opStrs = insn.opStr.split(',').map { it.trim() }.toList()

        for (opStr in opStrs) {
            val operand = block.parseOperand(opStr)
            operands.add(operand)
        }

        return operands
    }

    private fun getOpStrs(insn: CsInsn, block: Block): List<String> {
        // ymmN 与 xmmN 是同一个物理寄存器的两个视图 (256 位 / 低 128 位)，
        // 归一到 xmmN，否则同一个寄存器会被当成两个互不相干的容器。
        // 宽度信息不在寄存器名里，在内存操作数的 xmmword/ymmword 关键字上。
        return insn.opStr.split(',')
            .map { it.trim() }
            .map { if (it.matches(Regex("ymm\\d+"))) "x" + it.substring(1) else it }
            .toList()
    }

    /** 内存操作数的向量宽度：xmmword=16 字节，ymmword=32 字节，其余返回 null。 */
    private fun vectorWidthOf(opStr: String): Int? = when {
        opStr.startsWith("xmmword ptr") -> 16
        opStr.startsWith("ymmword ptr") -> 32
        else -> null
    }

    /** 数组描述符的元素宽度与 Java 类型；不是数组或不认识的描述符返回 null。 */
    private fun arrayElementLayout(descriptor: String): Pair<Int, String>? {
        val d = descriptor.replace('.', '/')
        if (!d.startsWith("[")) return null
        return when (d.getOrNull(1)) {
            'D' -> 8 to "double"
            'J' -> 8 to "long"
            'I' -> 4 to "int"
            'F' -> 4 to "float"
            'S' -> 2 to "short"
            'C' -> 2 to "char"
            'B' -> 1 to "byte"
            'Z' -> 1 to "boolean"
            else -> null
        }
    }

    /**
     * 从只读段读出一个向量常量。
     *
     * GraalVM 在支持 AVX 的机器上会把小数组的常量初始化向量化：常量整块放进
     * .rodata，用一条 vmovdqu 加载 16 或 32 字节，再一条 vmovdqu 整块写进数组。
     * 不认这个形状的话，整段数组初始化在还原结果里会完全消失。
     */
    private fun readVectorConstant(value: Memory, width: Int, block: Block): VectorConstant? {
        return try {
            val addr = (value.location as Long) - block.method.binaryFile.getBinaryAddrPrefix()
            VectorConstant(block.method.binaryFile.readMemory(addr, width))
        } catch (_: Exception) {
            null
        }
    }

    private fun extractRegisterAssigns() {
        traverse(null, method.root, func = { inputNode, blockNode ->
            blockNode.value.extractRegisterAssigns(inputNode)
        })

    }


    private fun extractRegistersAssigns(
        currentNode: BlockNode,
        inputNode: BlockNode?,
        visited: HashSet<BlockNode>
    ) {

        if (visited.contains(currentNode)) {
            return
        }

        visited.add(currentNode)
        currentNode.value.extractRegisterAssigns(inputNode)

        method.successors(currentNode).forEach {
            extractRegistersAssigns(it, currentNode, visited)
        }

    }

    private fun eliminateRedundantAssigns() {

        val routeCount = method.routes.size
        if (routeCount > 200) {
            Logger.INFO("  Route explosion detected: $routeCount routes, skipping eliminateRedundantAssigns")
            return
        }

        for (route in method.routes) {
            eliminateRedundantAssigns(route)
        }

        // 路径枚举没覆盖到的指令交给反向活跃变量分析判，不能当成"没走到就删"
        val liveness = RegisterLiveness(method, dataRegisters)
        liveness.run()

        for (node in nodes) {
            val block = node.value
            for (insn in block.insns) {
                if (insn !is AssignInsn) {
                    continue
                }
                insn.removable = checkRemovable(insn, liveness)
            }
        }
    }

    private fun eliminateRedundantAssigns(
        route: Route
    ) {
        var initSet = HashSet<String>()
        for (node in route.path.reversed()) {
            initSet = node.value.eliminateRedundantAssigns(initSet, route)
        }
    }

    /**
     * 这条赋值能不能删。
     *
     * 有路径覆盖到它时，判据是"所有覆盖到它的路径都说这个值之后再没人读"。
     *
     * 没有任何路径覆盖到时（路径枚举有递归深度、总访问次数、路由条数三道预算，
     * 分支一多就有块一条路径都走不到），只能靠兜底判断。兜底也要守住这个 pass 自己的规则：
     * **只有对寄存器的赋值才谈得上删**（见 [Block.eliminateRedundantAssigns]，
     * 写内存、写栈槽一律 `removeMap = false`）。原先的兜底路径把这条规则漏掉了，
     * 一律按"没走到就删"处理，连用户写的内存写入都删 —— compoundinterest 里
     * `balances[1][0] = ...` 就是这么静默没的。
     */
    private fun checkRemovable(insn: AssignInsn, liveness: RegisterLiveness): Boolean {
        if (insn.variable is NativeScalarLocal) return false
        var removable = true
        var hasEntry = false

        for (route in method.routes) {
            if (route.removeMap.contains(insn.addr)) {
                hasEntry = true
                removable = removable and route.removeMap[insn.addr]!!
            }
        }

        // Route enumeration can cover a definition without covering all of its
        // uses (notably a shared return reached from a loop). A fixed-point
        // liveness result must preserve results feeding restored exit reads.
        if (insn.retAssign && insn.variable.toString() in restoredLoopExitRegisters &&
            insn.addr in liveness.liveAssigns) return false
        if (hasEntry) return removable

        // 不是寄存器赋值，不删
        if (!dataRegisters.contains(insn.variable.toString())) return false

        // 循环体内的寄存器赋值不删，下一次迭代会读到
        for (node in nodes) {
            if (node.value.insns.contains(insn) && node.value.inLoop) {
                return false
            }
        }

        // 赋常量的那类交给活跃变量分析判：`reg = 1` 这种写下的值是确定的，
        // 活跃分析说后面有人读，就一定不是"没走到的路径上的噪声"。
        // 循环计数器的初始化正是这个形状 —— compoundinterest 里九处 `mov edx, 1`
        // 就是被"没走到就删"扔掉的，计数器因此接到了上一个还活着的定义
        // (二维数组的某一行)上，输出里于是出现"拿数组跟 6 比大小"。
        //
        // 其余形状暂时维持原样。把整批没覆盖到的寄存器赋值都恢复出来试过四次，
        // 每次 held-out 都变差 —— 多出来的语句会把下游的内联噪声折叠带偏，
        // 反而丢掉真实的调用。那是代码生成层的问题，不在这里解。
        val valueIsConstant = insn.value?.toString()?.matches(Regex("-?\\d+")) == true
        // 32 位寄存器之间的复制同理：它是整数值的交接(比如循环出口把结果交给调用实参)，
        // 活跃分析说后面有人读，就不是噪声。引用和地址不走 32 位寄存器。
        val reg32 = "(e(ax|bx|cx|dx|si|di|bp)|r(8|9|1[0-5])d)"
        val integerCopy = insn.oriInsn?.let { it.mnemonic == "mov" && Regex("$reg32, $reg32").matches(it.opStr.trim()) } == true &&
            dataRegisters.contains(insn.value?.toString())
        if (!valueIsConstant && !integerCopy) return true

        return liveness.deadAssigns[insn.addr] ?: false
    }

    private fun createRoute() {
        goThroughTotalVisits = 0
        val visitedEdges = HashSet<Pair<Long?, Long>>()
        goThrough(method.root) { blockNode, path ->
            if (blockNode.value.terminal && method.routes.size < MAX_ROUTES) {
                method.routes.add(Route(path))
            }

            var inputNode: BlockNode? = null

            if (path.size >= 2) {
                inputNode = path[path.size - 2]
            }
            // Each directed edge (inputNode → blockNode) only needs to be processed once;
            // calling analyzeAndAddVarMap multiple times per edge is redundant and
            // exponentially expensive when path count blows up.
            val edgeKey = Pair(inputNode?.value?.addr, blockNode.value.addr)
            if (visitedEdges.add(edgeKey)) {
                analyzeAndAddVarMap(inputNode, blockNode)
            }
        }
    }

    private fun goThrough(startNode: BlockNode, func: (BlockNode, ArrayList<BlockNode>) -> Unit) {
        goThrough(startNode, ArrayList<BlockNode>(), null, 0, func)
    }

    private fun goThrough(
        currentNode: BlockNode,
        path: ArrayList<BlockNode>,
        targetNode: BlockNode?,
        depth: Int,
        func: (BlockNode, ArrayList<BlockNode>) -> Unit
    ) {
        if (depth > MAX_RECURSION_DEPTH) return
        // Global visit budget: prevents 2^N path explosion for methods with many branches
        if (++goThroughTotalVisits > MAX_GOTO_TOTAL_VISITS) return

        path.add(currentNode)
        func.invoke(currentNode, path)

        when (currentNode) {
            is IfBlockNode -> {

                // while中的if，如果包含continue与break语句，则无法找到follow节点，此时因使用上一级的targetNode
                if (currentNode.type == IfBlockNode.Type.IF) {
                    goThrough(
                        currentNode.header,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode() ?: targetNode,
                        depth + 1,
                        func
                    )
                }

                if (currentNode.type == IfBlockNode.Type.IF || currentNode.type == IfBlockNode.Type.IF_THEN_ELSE) {
                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getThenNode()!!,
                        path.clone() as ArrayList<BlockNode>, currentNode.getFollowNode() ?: targetNode, depth + 1, func
                    )
                }


                if (currentNode.type == IfBlockNode.Type.IF_THEN_ELSE || currentNode.type == IfBlockNode.Type.IF_GOTO_ELSE) {
                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getElseNode()!!,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode() ?: targetNode,
                        depth + 1,
                        func
                    )
                }

            }

            is WhileBlockNode -> {
                if (currentNode.type == WhileBlockNode.Type.WHILE) {
                    goThrough(
                        currentNode.header,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode(),
                        depth + 1,
                        func
                    )

                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getLoopNode(),
                        path.clone() as ArrayList<BlockNode>, currentNode.getFollowNode(), depth + 1, func
                    )

                } else if (currentNode.type == WhileBlockNode.Type.DO_WHILE || currentNode.type == WhileBlockNode.Type.WHILE_TRUE) {
                    goThrough(
                        currentNode.getLoopNode(),
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode(),
                        depth + 1,
                        func
                    )
                }

            }

            is LatchBlockNode -> {
                // Node-level backstop: limit total visits per latch node
                val nodeAddr = currentNode.value.addr
                val visits = latchNodeVisits.getOrDefault(nodeAddr, 0) + 1
                latchNodeVisits[nodeAddr] = visits
                if (visits > MAX_NODE_VISITS) return

                val whileIndex = path.lastIndexOf(currentNode.whileNode)
                if (whileIndex < 0) {
                    // whileNode not in current path - skip traversal
                    return
                }
                var currentIndex = path.lastIndexOf(currentNode)
                val route = Route(path.subList(whileIndex, currentIndex + 1))
                if (this.latchRoutes[route] == null) {
                    this.latchRoutes[route] = 1
                } else {
                    if (this.latchRoutes[route]!! >= 2) {
                        return
                    }
                    this.latchRoutes[route] = 2
                }
                goThrough(currentNode.whileNode, path.clone() as ArrayList<BlockNode>, null, depth + 1, func)
                return
            }


            is ContinueBlockNode -> {
                // Node-level backstop: limit total visits per continue node
                val contAddr = currentNode.value.addr
                val contVisits = continueNodeVisits.getOrDefault(contAddr, 0) + 1
                continueNodeVisits[contAddr] = contVisits
                if (contVisits > MAX_NODE_VISITS) return

                val whileIndex = path.lastIndexOf(currentNode.whileNode)
                if (whileIndex < 0) {
                    // whileNode not in current path - skip traversal
                    return
                }
                var currentIndex = path.lastIndexOf(currentNode)
                val route = Route(path.subList(whileIndex, currentIndex + 1))
                if (this.continueRoutes[route] == null) {
                    this.continueRoutes[route] = 1
                } else {
                    if (this.continueRoutes[route]!! >= 2) {
                        return
                    }
                    this.continueRoutes[route] = 2
                }
                goThrough(currentNode.whileNode, path.clone() as ArrayList<BlockNode>, null, depth + 1, func)
                return
            }


            is BreakBlockNode -> {
                val whileNode = currentNode.whileNode
                whileNode.getFollowNode()?.let {
                    goThrough(
                        it,
                        path.clone() as ArrayList<BlockNode>,
                        null,
                        depth + 1,
                        func
                    )
                }
                return
            }

            is BlockNode -> {
                if (currentNode.value.terminal) {
                    return
                }

                if (method.successors(currentNode).isEmpty()) {
                    targetNode?.let { goThrough(targetNode, path.clone() as ArrayList<BlockNode>, null, depth + 1, func) }
                } else {
                    for (child in method.successors(currentNode)) {
                        goThrough(child.getUpdatedNode(), path.clone() as ArrayList<BlockNode>, targetNode, depth + 1, func)
                    }
                }
            }

        }

    }

    private fun analyzeAndAddVarMap(inputNode: BlockNode?, currentNode: BlockNode) {

        // 避免IfBlockNode与WhileBlockNode的header被分析两次
        if (inputNode?.value?.addr == currentNode.value.addr) {
            return
        }

        inputNode?.let { currentNode.value.addInputVarMap(it.value.getVarMapClone()) }
        currentNode.value.reGenerateVarMap(inputNode)
    }

    private fun calcDiffVars() {
        for (node in nodes) {
            node.value.calcDiffVars()
        }
    }

    private fun traverse(inputNode: BlockNode?, currentNode: BlockNode, func: (BlockNode?, BlockNode) -> Unit,
                         visited: MutableSet<BlockNode> = mutableSetOf()) {

        // 防止 CFG 中存在环时无限递归
        if (!visited.add(currentNode)) return

        func.invoke(inputNode, currentNode)

        when (currentNode) {
            is IfBlockNode -> {
                traverse(inputNode, currentNode.header, func, visited)

                currentNode.getThenNode()?.let { traverse(currentNode.header, it, func, visited) }
                if (currentNode.type == IfBlockNode.Type.IF_THEN_ELSE || currentNode.type == IfBlockNode.Type.IF_GOTO_ELSE) {
                    traverse(currentNode.header, currentNode.getElseNode()!!, func, visited)
                }
            }

            is WhileBlockNode -> {

                if (currentNode.type == WhileBlockNode.Type.WHILE) {
                    traverse(inputNode, currentNode.header, func, visited)
                    traverse(currentNode.header, currentNode.getLoopNode(), func, visited)
                } else if (currentNode.type == WhileBlockNode.Type.WHILE_TRUE || currentNode.type == WhileBlockNode.Type.DO_WHILE) {
                    traverse(inputNode, currentNode.getLoopNode(), func, visited)
                }
            }
        }

        method.successors(currentNode).forEach {
            traverse(currentNode, it, func, visited)
        }
    }

    /**
     * 将 Memory 对象解析为实际的 double 常量值。
     * 用于浮点指令 (movsd, divsd 等) 中的内存常量引用，
     * 例如 [rip+offset] 指向数据段中的 100.0。
     * 如果解析失败或值无效，返回原始对象。
     */
    private fun resolveMemoryToDouble(value: Any?, block: Block, single: Boolean = false): Any? {
        if (value !is Memory) return value
        try {
            val addr = (value.location as Long) - block.method.binaryFile.getBinaryAddrPrefix()
            if (single) {
                val floatValue = LEByteUtils.toFloat(block.method.binaryFile.readMemory(addr, 4))
                if (floatValue.isFinite() && floatValue != 0.0f) return floatValue
                return value
            }
            val bytes = block.method.binaryFile.readMemory(addr, 8)
            val doubleValue = LEByteUtils.toDouble(bytes)
            if (doubleValue.isFinite() && doubleValue != 0.0) {
                return doubleValue
            }
        } catch (_: Exception) { }
        return value
    }

    /**
     * 把一次向量写入拆成逐元素赋值。
     *
     * 目标必须是已知数组实例上的字段写入, 元素宽度从数组描述符取 ——
     * 取不到就返回 false, 由调用方按原样处理, 不猜。
     */
    private fun expandVectorStore(
        container: Any?,
        vector: VectorConstant,
        block: Block,
        insn: CsInsn
    ): Boolean {
        val fieldInfo = container as? InstanceFieldInfo ?: return false
        val baseOffset = (fieldInfo.fieldOffset as? Long)
            ?: (fieldInfo.fieldOffset as? Int)?.toLong()
            ?: return false
        // 数组的类型描述符在 ClassInstanceInfo.name 上 (className 恒为 java.lang.Class)
        val descriptor = when (val parent = fieldInfo.instance) {
            is ClassInstanceInfo -> parent.name
            else -> parent.className
        }
        val (elementSize, elementType) = arrayElementLayout(descriptor) ?: return false
        if (vector.bytes.size % elementSize != 0) return false

        block.removeLastInsn()
        val count = vector.bytes.size / elementSize
        for (i in 0 until count) {
            val slice = vector.bytes.copyOfRange(i * elementSize, (i + 1) * elementSize)
            val element: Any = when (elementType) {
                "double" -> LEByteUtils.toDouble(slice)
                "float" -> LEByteUtils.toFloat(slice)
                "long" -> LEByteUtils.toLong(slice)
                "int" -> LEByteUtils.toInt(slice)
                else -> return false
            }
            block.addInsn(
                AssignInsn(
                    insn.address + i,
                    InstanceFieldInfo(fieldInfo.instance, baseOffset + i * elementSize, elementType),
                    element, false, if (i == 0) insn else null
                )
            )
        }
        return true
    }

    private val nativeWideMultiplyConversions by lazy {
        val flow=nativeArrayRegisterFlow
        if(flow==null) emptySet() else flow.instructions.values.filter { i ->
            i.op=="imul" && i.args.size==2 && i.args.all { io.vlinx.image.analyzer.ir1.analysis.NativeSignedIntExtension.prove(flow,i.address,it) }
        }.flatMap { i -> i.args.flatMap { operand ->
            io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow(flow).wordDefinitions(i.address,operand).orEmpty().map { it.address }
        } }.toSet()
    }
    private val nativeArrayLoadTypes = hashMapOf<Long, String>()
    private val nativeArrayLoadLocals = hashMapOf<Long, NativeScalarLocal>()
    private val nativeArrayLoadValues = hashMapOf<Long, Pair<Block, InstanceFieldInfo>>()
    private val nativeArrayRegisterFlow by lazy { io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) }
    private val nativeArrayCreations by lazy {
        if (!options.parseMethodInvoke || method.entryParameterTypes.values.none { it == "int" }) emptyMap()
        else io.vlinx.image.analyzer.ir1.analysis.NativeArrayAllocation.prove(method)
            .filter { method.entryParameterTypes[it.length] == "int" }.associateBy { it.start }
    }
    private fun createdArray(c: io.vlinx.image.analyzer.ir1.analysis.NativeArrayAllocationRegion.Candidate): InstanceInfo =
        object : InstanceInfo(0, 0, c.descriptor) { override fun toString() = "nativeArray${c.start.toString(16)}" }
    internal fun nativeArrayLocalType(name: String): String? =
        nativeArrayLoadLocals.values.singleOrNull { it.name == name }?.type

    internal fun nativeArrayRegister(at: Long, register: String, create: Boolean): InstanceInfo? {
        val flow = nativeArrayRegisterFlow ?: return null
        nativeArrayCreations.values.singleOrNull { flow.pointer(at, NativeValueFlow.Location.Register(register)) == it.owner }
            ?.let { return createdArray(it) }
        val producer = io.vlinx.image.analyzer.ir1.analysis.NativeArrayReferenceRoot.find(
            flow, at, register, nativeArrayLoadTypes.keys)?.address ?: return null
        val type = nativeArrayLoadTypes[producer] ?: return null
        if (!create && producer !in nativeArrayLoadLocals) return null
        val local = nativeArrayLoadLocals.getOrPut(producer) {
            NativeScalarLocal("nativeRow${producer.toString(16)}", io.vlinx.image.analyzer.util.ClassNameUtils.descriptorToType(type))
        }
        return object : InstanceInfo(0, 0, type) { override fun toString() = local.toString() }
    }

    private fun applyAssign(container: Any?, originalValue: Any?, block: Block, insn: CsInsn) {
        val scalar = if (options.parseMethodInvoke && method.restoreConditionalValues && container is Register)
            conditionalValues?.nonCyclicValue(insn.address + insn.size,
                if (insn.mnemonic == "idiv") "eax" else insn.opStr.substringBefore(',').trim()) else null
        val value = if (scalar != null && NativeConditionalValues.hasCall(scalar)) conditionalExpression(scalar) else originalValue
        if (ASSIGN_TRACE.contains(insn.address)) Logger.INFO("assign-trace 0x${insn.address.toString(16)} ${insn.mnemonic} ${insn.opStr} container=$container original=${originalValue?.javaClass?.simpleName}:$originalValue scalar=$scalar -> $value reaching(src)=${NativeValueFlow.register(insn.opStr.substringAfterLast(',').trim())?.let { r -> nativeArrayRegisterFlow?.reaching(insn.address, r)?.map { it.toString(16) } }}\n" + Throwable().stackTrace.take(4).joinToString("\n"))
        if (container is Register && value is InstanceFieldInfo && value.className.startsWith("[") &&
            NativeValueFlow.memory(insn.opStr.substringAfter(",").trim())?.bytes == 4 &&
            NativeValueFlow.number(value.fieldOffset.toString())?.let { it >= 8L } != false) {
            nativeArrayLoadTypes[insn.address] = value.className
            nativeArrayLoadValues[insn.address] = block to value
        }
        if (container is Container) {
            block.setContainerValue(container, value)
            // 值里引用了目标寄存器自己(r11 = r11 + 6)，或者值就是一个在循环里被改写的寄存器：
            // 之后读这个寄存器必须指向这条赋值的结果本身。再按表达式展开，要么把自更新
            // 算两遍，要么拿到进入循环前的旧值。
            if (options.parseMethodInvoke && container is Register && userFrame(insn.address) && selfBound(container, value, insn, block)) {
                block.setContainerValue(container, container.toString())
            }
            block.removeLastInsn()
            block.addInsn(
                AssignInsn(
                    insn.address,
                    container,
                    value, false, insn
                )
            )
        } else if (container is InstanceInfo) {
            // x86_64 mov 到实例字段: mov [instance+offset], value
            // InstanceFieldInfo 不是 Container，但语义上是有效的赋值目标 (字段写入)
            block.removeLastInsn()
            block.addInsn(
                AssignInsn(
                    insn.address,
                    container,
                    value, false, insn
                )
            )
        } else {
            Logger.ERROR("Can't parse target to a container: ${InsnUtils.insnToStr(insn)}")
            throw AnalyzerException("Can't parse target to a container: ${InsnUtils.insnToStr(insn)}")
        }
    }

    private fun calcTargetAddr(opStr: String, block: Block, insn: CsInsn): Long {
        val value = DynamicAsmOpExpression(opStr, block, Location.SOURCE, insn).value
        if (!NumberUtils.isValidLong(value)) {
            throw AnalyzerException("Invalid target addr: ${InsnUtils.insnToStr(insn)}")
        }
        return NumberUtils.toLong(value!!)
    }

    /**
     * 尝试解析间接调用的 vtable 目标。
     *
     * 识别模式：
     *   mov rax, qword ptr [rdi]      ; 从对象加载 hub/vtable 指针
     *   mov rax, qword ptr [rax+off]  ; 加载 vtable slot
     *   call rax                      ; 间接调用
     * 或直接：
     *   call qword ptr [rax+off]      ; 从 vtable 直接调用
     *
     * 通过 SVMMethodMapping 可以将 vtable slot 的代码地址解析为方法名。
     * 但由于 vtable slot 的值是运行时地址，这里只尝试基于操作数模式识别。
     *
     * @return 解析得到的目标方法地址，或 null 表示无法解析
     */
    private fun resolveVtableCall(block: Block, insn: CsInsn): Long? {
        // 模式: call qword ptr [reg+offset] — 尝试从已知的寄存器值 + offset 计算
        val opStr = insn.opStr?.trim() ?: return null
        val memCallPattern = Regex("""qword ptr \[(\w+) \+ (0x[0-9a-fA-F]+|\d+)\]""")
        val match = memCallPattern.find(opStr)
        if (match != null) {
            val reg = match.groupValues[1]
            val offset = NumberUtils.toLong(match.groupValues[2])
            // 尝试从寄存器获取基址
            val baseValue = block.getContainerValue(reg)
            if (baseValue != null && NumberUtils.isValidLong(baseValue.toString())) {
                val baseAddr = NumberUtils.toLong(baseValue.toString())
                // 从内存读取目标方法地址
                val targetAddr = readCodePointer(baseAddr + offset)
                if (targetAddr != null && targetAddr > 0) {
                    val methodInfo = method.binaryFile.svmMapping().getMethodInfo(targetAddr)
                    if (methodInfo != null) {
                        Logger.DEBUG("Resolved vtable call at 0x${insn.address.toString(16)}: " +
                                "[$reg+${match.groupValues[2]}] → ${methodInfo.qualifiedName}")
                        return targetAddr
                    }
                }
            }
        }

        // 模式: call reg — 尝试从寄存器获取目标地址
        if (opStr.matches(Regex("""[re]?\w{2,3}"""))) {
            val regValue = block.getContainerValue(opStr)
            if (regValue != null && NumberUtils.isValidLong(regValue.toString())) {
                val addr = NumberUtils.toLong(regValue.toString())
                if (addr > 0) {
                    val methodInfo = method.binaryFile.svmMapping().getMethodInfo(addr)
                    if (methodInfo != null) {
                        Logger.DEBUG("Resolved indirect call at 0x${insn.address.toString(16)}: " +
                                "$opStr=0x${addr.toString(16)} → ${methodInfo.qualifiedName}")
                        return addr
                    }
                }
            }
        }

        return null
    }

    /**
     * 从二进制文件中读取一个 8 字节代码指针（little-endian）。
     */
    private fun readCodePointer(addr: Long): Long? {
        return try {
            val bytes = method.binaryFile.readMemory(addr, 8)
            LEByteUtils.toLong(bytes)
        } catch (e: Exception) {
            null
        }
    }
}
