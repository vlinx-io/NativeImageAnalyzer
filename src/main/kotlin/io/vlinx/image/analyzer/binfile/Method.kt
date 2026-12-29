package io.vlinx.image.analyzer.binfile

import capstone.Capstone.CsInsn
import com.google.common.graph.Graph
import com.google.common.graph.GraphBuilder
import com.google.common.graph.MutableGraph
import com.google.common.graph.Traverser
import io.vlinx.image.analyzer.AppOptions
import io.vlinx.image.analyzer.ExceptionRegionAnalyzer
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir0.analysis.ICodeAnalyzer
import io.vlinx.image.analyzer.ir0.analysis.AnalysisOptions
import io.vlinx.image.analyzer.ir0.operand.PointerOperand
import io.vlinx.image.analyzer.ir0.operand.StackOperand
import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.ir0.analysis.Route
import io.vlinx.image.analyzer.ir0.variable.Parameter
import io.vlinx.image.analyzer.ir0.variable.RetValue
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import io.vlinx.image.analyzer.util.AsmUtils
import io.vlinx.image.analyzer.util.GraphUtils
import io.vlinx.image.analyzer.util.InsnUtils
import io.vlinx.logging.Logger


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-15
 * @version 1.0.0
 */

class Method(val binaryFile: BinaryFile, val addr: Long, var name: String) {

    lateinit var root: BlockNode
    var analyzed = false

    private val asmInsns = LinkedHashMap<Long, CsInsn>()
    private val blockNodes = LinkedHashMap<Long, BlockNode>()
    private var cfg: MutableGraph<BlockNode> = GraphBuilder.directed().allowsSelfLoops(true).build()

    internal var restoreConditionalValues = false
    internal val multiTailLoopBlocks = hashSetOf<Long>()
    internal val nativeSleepMillis = HashMap<Long, Long>()
    internal val nativeApiBranches = HashMap<Long, Boolean>()
    internal val nativeStringEquals = HashMap<Long, String>()
    internal val nativeDefaultedParsingCalls = linkedSetOf<Long>()
    internal var nativeOptionalStringInput: io.vlinx.image.analyzer.ir1.analysis.NativeOptionalArrayInput.Proof? = null
    internal val nativeConstructedPrints = HashMap<Long, io.vlinx.image.analyzer.ir1.analysis.NativeLiteralPrint.Arguments>()
    internal val nativeArrayResults = linkedMapOf<Long, io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Pointer>()
    internal val nativeArrayLengths = linkedMapOf<Long, io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow.Value>()
    internal var nativeArrayFlow: io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow? = null
    internal fun nativeArrayResult(at: Long, register: String): RetValue? {
        if (nativeArrayResults.isEmpty()) return null
        val pointer = nativeArrayFlow?.pointer(at, io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location.Register(register)) ?: return null
        val producer = nativeArrayResults.entries.singleOrNull { it.value == pointer }?.key ?: return null
        return nativeCallReturnSequences[producer]?.let(::getRetValue)
    }
    internal fun nativeArrayLength(at: Long, operand: String): Any? {
        if (nativeArrayLengths.isEmpty()) return null
        val flow = nativeArrayFlow ?: return null
        val scalar = io.vlinx.image.analyzer.ir1.analysis.NativeScalarFlow(flow).value(at, operand) ?: return null
        val producer = nativeArrayLengths.entries.singleOrNull { it.value == scalar }?.key ?: return null
        val result = nativeCallReturnSequences[producer]?.let(::getRetValue) ?: return null
        return io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation("arrayLength", 4, listOf(result))
    }
    internal val nativeApiCalls = HashMap<Long, io.vlinx.image.analyzer.ir1.analysis.NativeApiCall>()
    internal val nativeScalarCalls = linkedSetOf<Long>()
    internal val nativeCallReturnSequences = HashMap<Long, Int>()
    internal val nativeThreadStatements = HashMap<Long, String>()
    // Full-class output retains native synthetic methods; a new javac lambda
    // must not allocate another method with the same synthetic name.
    internal var nativeRunnableAsAnonymous = false
    internal var originalIfEdges: Map<Long, Pair<Long, Long>> = emptyMap()
    internal var normalPostdominators: io.vlinx.image.analyzer.ir1.analysis.NormalPostdominators<Long>? = null

    val routes = LinkedHashSet<Route>()

    val parameters = HashSet<Parameter>()
    lateinit var analyzer: ICodeAnalyzer

    var startAddr: Long = 0
    var endAddr: Long = 0

    var tlabSequence: Int = 0
    var retSequence: Int = 0
    var stackSize = 0

    private val retValues = HashMap<Int, RetValue>()

    /**
     * 字符串拼接结果信息 (由 PatternTransformer 填充, JavaCodeGenerator 消费)
     * key: 结果变量名 (如 "Class{java.lang.String}_1")
     * value: 拼接表达式 (如 '"3 + 5 = " + 8')
     * 
     * 全局共享的 concatResults (用于非循环体的第一次匹配)
     */
    val concatResults = LinkedHashMap<String, String>()

    /**
     * 每个 Block 独立的 concatResults。
     * key: Block (块对象)
     * value: 该块内的 concatResults map
     * 
     * 循环体内同一个 Class{java.lang.String}_N 可能每次迭代对应不同的拼接表达式
     * (如 peeled iteration 用常量 0，loop iteration 用符号变量 sp_72)，
     * 所以需要 per-block 存储。
     */
    val blockConcatResults = LinkedHashMap<Block, LinkedHashMap<String, String>>()

    /**
     * 循环内的字符串拼接结果 (与 concatResults 分开存储)
     * 
     * 当 peeled iteration (循环外) 和 loop body (循环内) 对同一个
     * Class{java.lang.String}_N 有不同的拼接表达式时，
     * concatResults 存非循环版本，loopConcatResults 存循环版本。
     */
    val loopConcatResults = LinkedHashMap<String, String>()

    /**
     * 检测到的循环展开信息 (由 PatternTransformer 填充, JavaCodeGenerator 消费)
     *
     * 当 GraalVM 将简单 for 循环完全展开后, 每次迭代变成独立的 block,
     * 但 concatResults 中仍然可以看到递增的常量模式 (如 "index: " + 0, "index: " + 1, ...).
     * 此结构记录了识别到的展开模式:
     *   - prefix: 字符串前缀 (如 "index: ")
     *   - startValue: 起始值 (如 0)
     *   - count: 迭代次数 (如 10)
     *   - printMethod: 输出方法 (如 "System.out.println")
     *
     * 为 null 表示未检测到循环展开。
     */
    var detectedUnrolledLoop: UnrolledLoopInfo? = null

    data class UnrolledLoopInfo(
        val prefix: String,
        val startValue: Int,
        val count: Int,
        val printMethod: String
    )

    var javaMain = false
    /** Proven entry state after this class's runtime initializer. Never mutates image bytes. */
    var entryScalarValues: Map<String, Long> = emptyMap()
    var entryParameterTypes: Map<String, String> = emptyMap()
    /** Native return-type proof; this does not itself bind a Java return expression. */
    var nativeReturnType: String? = null
    var explicitNativeParameters = false
    var initializedHeapReferences: Map<Long, Long> = emptyMap()
    var initializedReferenceBranches: Map<Long, Boolean> = emptyMap()
    var classInitializationPrefix: String = ""

    /**
     * 内联方法调用栈映射 (由 Amd64CodeAnalyzer 在分析阶段填充)
     *
     * key: 指令绝对地址
     * value: 从最内层到最外层的内联帧列表
     *
     * 仅包含 inline depth > 1 的地址 (即实际存在内联的位置)
     * 用于 JavaCodeGenerator 的通用内联方法识别与折叠
     */
    val inlineStacks = java.util.TreeMap<Long, List<SVMMethodMapping.ResolvedInlineFrame>>()

    /**
     * 异常处理区域列表 (由 Amd64CodeAnalyzer 在分析阶段填充)
     * 每个区域描述一个 try 块范围及对应的 catch 处理器地址
     */
    val exceptionRegions = mutableListOf<ExceptionRegionAnalyzer.ExceptionRegion>()

    /** 只能经异常边到达的 catch 代码体入口块。普通控制流永远走不到它们。 */
    val isolatedCatchBodyNodes = mutableListOf<BlockNode>()

    /**
     * 数组实例 → 它的元素个数，形如 `Class{[I}_1` → `ret_0`。
     *
     * 分配数组时编译器把元素个数写进对象头的长度字段(偏移 4)，这条写入随后
     * 会被当成分配噪声删掉。它记的正是数组长度，所以在删之前先收下来 ——
     * 代码生成阶段要靠它补出 `int[] arr = new int[n]` 的声明。
     */
    val arrayLengths = LinkedHashMap<String, String>()

    /**
     * 查询指定地址的内联上下文。
     *
     * 使用 floorEntry 近似匹配：对于没有精确 IP 条目的地址，
     * 返回前一个已知 IP 的内联上下文（GraalVM 只在 safepoint 记录变更）。
     *
     * @param addr 指令地址
     * @return 最内层被内联方法的短名称 (如 "Random.nextInt")，无内联返回 null
     */
    /**
     * 帧记录的查询地址。
     *
     * SVM 的 CodeInfo 按 IP 记帧，调用点记的是**返回地址**（栈回溯拿到的就是返回地址），
     * 所以查 call 指令自己的地址会落到上一个调用的记录上（filewrite 实测差 143 字节）。
     * call/bl/blr 一律换成下一条指令的地址。
     */
    fun frameLookupAddr(addr: Long): Long {
        val insn = asmInsns[addr] ?: return addr
        val m = insn.mnemonic
        if (m != "call" && m != "bl" && m != "blr") return addr
        val idx = getIndexOfAsmInsn(addr)
        return if (idx >= 0) getAsmInsnByIndex(idx + 1)?.address ?: addr else addr
    }

    fun getInnermostInlinedMethod(addr: Long): String? {
        val stack = getInlineStackAt(addr) ?: return null
        return stack[0].shortQualifiedName
    }

    /**
     * 获取指定地址的完整内联调用栈。
     *
     * @param addr 指令地址
     * @return 内联帧列表 (从最内层到最外层)，无内联返回 null
     */
    fun getInlineStackAt(addr: Long): List<SVMMethodMapping.ResolvedInlineFrame>? {
        val lookup = frameLookupAddr(addr)

        // 精确命中: 这个地址上正好有记录(调用的返回地址、或安全点自己的地址)
        inlineStacks[lookup]?.let { return if (it.size > 1) it else null }

        // 没有记录 —— 普通指令(mov/add/cmp)本来就不记帧。它夹在前后两条记录之间,
        // 只可能在两边都还没退出的那些内联帧里: 取两条栈从外层数的公共部分
        // (栈是 innermost→outermost, 所以比公共后缀)。更内层的帧在它之前已经返回、
        // 或要到它之后才进入。公共部分只剩方法自己 → 按用户代码算。
        val floor = inlineStacks.floorEntry(lookup)?.takeIf { it.key >= startAddr }?.value ?: return null
        val ceiling = inlineStacks.higherEntry(lookup)?.takeIf { endAddr <= 0L || it.key < endAddr }?.value
            ?: return if (floor.size > 1) floor else null

        var n = 0
        while (n < floor.size && n < ceiling.size &&
            floor[floor.size - 1 - n].qualifiedName == ceiling[ceiling.size - 1 - n].qualifiedName) n++
        if (n <= 1) return null
        return floor.subList(floor.size - n, floor.size)
    }

    /**
     * 调用地址 → 活跃区间拆分给这次调用的返回值寄存器起的名字。
     *
     * 调用把返回值写进 rax/xmm0，这次写入在 IR1 里没有对应的语句(只有 ret_N)，
     * 所以拆分改不到它 —— 名字只出现在后面读它的语句上。代码生成合成
     * `double xmm0 = scanner.nextDouble()` 这类声明时要照着这里取名，
     * 否则声明叫 xmm0、使用叫 xmm0_v9，对不上。
     */
    val splitReturnRegisterNames = HashMap<Long, String>()

    /**
     * 同上，但一次调用写掉的两个返回值寄存器（rax 与 xmm0）各自的版本名都记着。
     * 只记一个的话，rax 和 xmm0 谁后处理谁赢，nextDouble 的返回值就被记成 rax 的版本名，
     * 存栈的 `sp_32 = xmm0` 对不上（retirement 实测）。
     */
    val splitReturnRegisterNameSet = HashMap<Long, MutableSet<String>>()

    /** Native operand names after live-range splitting, indexed by the original instruction. */
    val splitRegisterNames = HashMap<Long, Map<String, String>>()

    /** Construction stores consumed by a proved native varargs expansion. */
    val consumedVarargsStores = HashSet<Long>()

    /**
     * 变量表：每个存储位置（栈槽、寄存器版本、返回值）对应哪个 Java 变量。
     * Phase 3.5 拆分之后建好，代码生成只查表换名，不再按文本猜变量身份。
     */
    var variableTable: io.vlinx.image.analyzer.ir1.analysis.VariableTable? = null

    var r2CCode = ""

    private var asmInsnListCache: ArrayList<CsInsn>? = null
    private var asmInsnIndexCache: HashMap<Long, Int>? = null

    private fun ensureAsmIndexCache(): Pair<ArrayList<CsInsn>, HashMap<Long, Int>> {
        val list = asmInsnListCache
        val idxMap = asmInsnIndexCache
        if (list != null && idxMap != null) return list to idxMap
        val newList = ArrayList<CsInsn>(asmInsns.size)
        val newIdx = HashMap<Long, Int>(asmInsns.size * 2)
        var i = 0
        for ((addr, insn) in asmInsns) {
            newList.add(insn)
            newIdx[addr] = i++
        }
        asmInsnListCache = newList
        asmInsnIndexCache = newIdx
        return newList to newIdx
    }

    fun addAsmInsn(insn: CsInsn) {
        val existed = asmInsns.put(insn.address, insn) != null
        if (existed) {
            asmInsnListCache = null
            asmInsnIndexCache = null
        } else {
            val list = asmInsnListCache
            val idxMap = asmInsnIndexCache
            if (list != null && idxMap != null) {
                idxMap[insn.address] = list.size
                list.add(insn)
            }
        }
    }

    fun getAsmInsnByAddr(addr: Long): CsInsn? {
        return asmInsns[addr]
    }

    fun getAsmInsnByIndex(index: Int): CsInsn? {
        val list = ensureAsmIndexCache().first
        return if (index in 0 until list.size) list[index] else null
    }

    fun getIndexOfAsmInsn(insn: CsInsn): Int {
        val idx = ensureAsmIndexCache().second[insn.address] ?: return -1
        return if (asmInsnListCache?.get(idx) === insn) idx else -1
    }

    fun getIndexOfAsmInsn(addr: Long): Int {
        return ensureAsmIndexCache().second[addr] ?: -1
    }

    fun removeAsmInsn(addr: Long) {
        if (this.asmInsns.remove(addr) != null) {
            asmInsnListCache = null
            asmInsnIndexCache = null
        }
    }

    fun getAsmInsnsSize(): Int {
        return this.asmInsns.size
    }

    fun reAnalyze(options: AnalysisOptions) {
        clearAnalyzeResult()
        analyze(options)
    }

    fun combine(method: Method) {
        method.asmInsns.putAll(method!!.asmInsns)
        method.endAddr = method.endAddr
    }

    private fun clearAnalyzeResult() {
        nativeSleepMillis.clear()
        nativeApiBranches.clear()
        nativeConstructedPrints.clear()
        nativeStringEquals.clear()
        nativeDefaultedParsingCalls.clear()
        nativeOptionalStringInput = null
        nativeApiCalls.clear()
        multiTailLoopBlocks.clear()
        nativeArrayResults.clear()
        nativeArrayLengths.clear()
        nativeArrayFlow = null
        nativeCallReturnSequences.clear()
        nativeScalarCalls.clear()
        restoreConditionalValues = false
        originalIfEdges = emptyMap()
        normalPostdominators = null
        this.analyzed = false
        this.blockNodes.clear()
        this.cfg = GraphBuilder.directed().allowsSelfLoops(true).build<BlockNode>()
        this.parameters.clear()
        this.retSequence = 0
        this.tlabSequence = 0
        this.stackSize = 0
    }

    fun analyze() {
        if (analyzed) return
        analyze(AnalysisOptions())
        this.analyzed = true
    }

    fun analyzeWithoutCall() {
        if (analyzed || this.parameters.isNotEmpty()) return
        val options = AnalysisOptions()
        options.parseMethodInvoke = false
        analyze(options)
    }

    fun analyze(options: AnalysisOptions) {
        clearAnalyzeResult()
        this.analyzer = this.binaryFile.createCodeAnalyzer(options, this)
        this.analyzer.analyze()
    }

    fun getASM(withAddr: Boolean = true): String {
        val builder = StringBuilder()
        this.asmInsns.values.forEach {
            builder.append(InsnUtils.insnToStr(it, withAddr) + "\n")
        }
        return builder.toString()
    }

    fun printAsm() {
        println(getASM())
    }

    fun getAsmForLookup(): String {

        if (this.endAddr < this.startAddr) {
            throw Exception("Illegal method range [0x${this.startAddr.toString(16)},0x${this.endAddr.toString(16)}]")
        }

        val code = this.binaryFile.readMemory(this.startAddr, (this.endAddr - this.startAddr + 1).toInt())

        val platform = when (this.binaryFile) {
            is Amd64BinaryFile -> Platforms.AMD64
            is Aarch64BinaryFile -> Platforms.aarch64
            else -> Platforms.UNKNOWN
        }

        var asm = AsmUtils.disasm(code, platform)
        while (asm.endsWith("int3 \n")) {
            asm = asm.removeSuffix("int3 \n")
        }

        return asm
    }

    fun getSortedParameters(): List<Parameter> {
        return this.parameters.sortedBy {
            val locationStr = it.location.toString()
            if (this.analyzer.floatRegisters.contains(locationStr)) {
                100 + this.analyzer.floatRegisters.indexOf(locationStr)
            } else if (this.analyzer.paramRegisters.contains(locationStr)) {
                this.analyzer.paramRegisters.indexOf(locationStr)
            } else {
                val pointer = it.location as PointerOperand
                val stack = pointer.addr as StackOperand
                200 + Integer.decode(stack.indexInStmt)
            }
        }
    }

    fun addParameter(param: Parameter) {
        if (AppOptions.debug) {
            Logger.DEBUG("Add parameter: ${param.location}")
        }
        this.parameters.add(param)
    }

    fun getParameter(varName: String): Parameter? {
        for (param in this.parameters) {
            if (param.toVariable().toString() == varName) {
                return param
            }
        }

        return null
    }

    fun condSuccessor(blockNode: BlockNode): BlockNode? {
        val successors = this.successors(blockNode)

        if (blockNode.value.lastInsn() is IfInsn) {
            val ifInsn = blockNode.value.lastInsn() as IfInsn

            successors.forEach {
                if (it.value.addr == ifInsn.target || ifInsn.target + Constants.LOOP_ADDR_PREFIX == it.value.addr) {
                    return it
                }
            }
        }

        return null
    }

    fun directSuccessor(blockNode: BlockNode): BlockNode? {
        val successors = this.successors(blockNode)

        if (blockNode.value.lastInsn() is IfInsn) {
            val ifInsn = blockNode.value.lastInsn() as IfInsn
            successors.forEach {
                if (it.value.addr != ifInsn.target && ifInsn.target + Constants.LOOP_ADDR_PREFIX != it.value.addr) {
                    return it
                }
            }
        } else {
            if (successors.size > 0) {
                return successors.elementAt(0)
            }
        }


        return null
    }

    fun addCFGNode(node: BlockNode) {
        this.cfg.addNode(node)
    }

    fun removeCFGNode(node: BlockNode) {
        if (AppOptions.debug) {
            Logger.DEBUG("Remove $node")
        }
        this.cfg.removeNode(node)
    }

    fun removeEdge(node1: BlockNode, node2: BlockNode) {
        if (AppOptions.debug) {
            Logger.DEBUG("Remove $node1 <-> $node2")
        }

        this.cfg.removeEdge(node1, node2)
    }

    fun putEdge(node1: BlockNode, node2: BlockNode) {
        if (AppOptions.debug) {
            Logger.DEBUG("Put $node1 <-> $node2")
        }
        this.cfg.putEdge(node1, node2)
    }

    fun addBlockNode(addr: Long, blockNode: BlockNode) {

        if (AppOptions.debug) {
            Logger.DEBUG("Add node $blockNode")
        }

        this.blockNodes[addr] = blockNode
        if (addr == this.root.value.addr) {
            this.root = blockNode
            this.addCFGNode(this.root)
        }
    }

    fun getBlockNodes(sorted: Boolean = false): MutableCollection<BlockNode> {
        if (sorted) {
            return this.blockNodes.toSortedMap().values
        }

        return this.blockNodes.values
    }

    fun getBlockNode(addr: Long): BlockNode? {
        return this.blockNodes[addr]
    }

    fun successors(node: BlockNode): Set<BlockNode> {
        if (!this.cfg.nodes().contains(node)) return LinkedHashSet()
        return LinkedHashSet(this.cfg.successors(node).sortedBy { it.value.addr })
    }

    fun predecessors(node: BlockNode): Set<BlockNode> {
        if (!this.cfg.nodes().contains(node)) return LinkedHashSet()
        return LinkedHashSet(this.cfg.predecessors(node).sortedBy { it.value.addr })
    }

    fun getCFGNodes(): Set<BlockNode> {
        return LinkedHashSet(this.cfg.nodes().sortedBy { it.value.addr })
    }

    fun exportCFG(path: String) {
        GraphUtils.exportDot(this.cfg as Graph<Any>, path)
    }

    fun depthFirstPreOrder(startNode: BlockNode): Iterable<BlockNode> {
        // 使用排序后的 successors 确保 DFS 遍历顺序确定
        // 防御性检查: 图操作(processWhile/processIf)可能导致某些节点不在CFG中
        val sortedGraph = Traverser.forGraph<BlockNode> { node ->
            if (this.cfg.nodes().contains(node)) {
                this.cfg.successors(node).sortedBy { it.value.addr }
            } else {
                emptyList()
            }
        }
        return sortedGraph.depthFirstPreOrder(startNode)
    }

    fun removeUnconnectedNodes() {
        val connected = HashSet<BlockNode>()
        collectReachableNodes(this.root, connected)
        // catch 代码体从 root 到不了，但异常表记着它会被执行，不是没连上的垃圾
        for (node in isolatedCatchBodyNodes) collectReachableNodes(node, connected)

        val nodes = LinkedHashSet<BlockNode>()
        nodes.addAll(this.getCFGNodes())
        nodes.filter { !connected.contains(it) }.forEach { this.removeCFGNode(it) }
    }

    private fun collectReachableNodes(node: BlockNode, visited: HashSet<BlockNode>) {
        if (!visited.add(node)) return

        // For structured nodes, also traverse their internal sub-graphs
        // which are not connected via raw CFG edges after structuring
        when (node) {
            is WhileBlockNode -> {
                collectReachableNodes(node.header, visited)
                collectReachableNodes(node.getLoopNode(), visited)
            }
            is IfBlockNode -> {
                collectReachableNodes(node.header, visited)
                node.getThenNode()?.let { collectReachableNodes(it, visited) }
                node.getElseNode()?.let { collectReachableNodes(it, visited) }
            }
        }

        // Follow raw CFG edges
        if (this.cfg.nodes().contains(node)) {
            this.cfg.successors(node).forEach { collectReachableNodes(it, visited) }
        }
    }

    fun getIR0(brief: Boolean, showRemovable: Boolean): String {
        return getIR0(this.root, 0, brief, showRemovable, HashSet())
    }

    // Structured nodes re-enter getIR0 with fresh local sets. Share the traversal
    // set across those calls too, so a back edge cannot expand the graph again.
    private val ir0Traversal = ThreadLocal<HashSet<BlockNode>>()

    fun getIR0(
        node: BlockNode,
        level: Int,
        brief: Boolean,
        showRemovable: Boolean,
        visited: HashSet<BlockNode>
    ): String {
        val outer = ir0Traversal.get()
        val seen = outer ?: visited.also { ir0Traversal.set(it) }
        try {
            return renderIR0(node, level, brief, showRemovable, seen)
        } finally {
            if (outer == null) ir0Traversal.remove()
        }
    }

    private fun renderIR0(
        node: BlockNode,
        level: Int,
        brief: Boolean,
        showRemovable: Boolean,
        visited: HashSet<BlockNode>
    ): String {
        val builder = StringBuilder()

        // 防止嵌套过深导致StackOverflow
        if (level > 64) {
            return ""
        }

        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        // 使用地址比较防止 getUpdatedNode 返回不同引用导致无限循环
        val addr = node.value.addr
        if (visited.any { it.value.addr == addr }) {
            builder.appendLine("$tab${node}")
            return builder.toString()
        }

        visited.add(node)

        builder.append(node.getIR0(brief, showRemovable, level))

        val succs = this.successors(node).toList()
        succs.forEach {
            var target = it.getUpdatedNode()
            builder.append(this.getIR0(target, level, brief, showRemovable, visited))
        }

        return builder.toString()
    }

    fun getIR1(breif: Boolean): String {
        return getIR1(this.root, 0, HashSet(), breif)
    }

    fun getIR1(
        node: BlockNode,
        level: Int,
        visited: HashSet<BlockNode>,
        breif: Boolean
    ): String {
        val builder = StringBuilder()

        // 防止嵌套过深导致StackOverflow
        if (level > 64) {
            return ""
        }

        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        // 使用地址比较防止 getUpdatedNode 返回不同引用导致无限循环
        val addr = node.value.addr
        if (visited.any { it.value.addr == addr }) {
            builder.appendLine("$tab${node}")
            return builder.toString()
        }

        visited.add(node)

        builder.append(node.getIR1(level, breif))

        this.successors(node).forEach {
            var target = it.getUpdatedNode()
            builder.append(this.getIR1(target, level, visited, breif))
        }

        return builder.toString()
    }

    fun getRetValue(sequence: Int): RetValue? {
        return this.retValues[sequence]
    }

    fun addRetValue(retValue: RetValue) {
        this.retValues[retValue.sequence] = retValue
    }

    fun printDiffVariables() {
        this.cfg.nodes().filter { it.value.diffVariables.isNotEmpty() }.forEach { node ->
            println(node)
            node.value.diffVariables.forEach {
                println("\t$it")
            }
        }
    }

    fun cloneCFG(): MutableGraph<BlockNode> {
        val cfg: MutableGraph<BlockNode> = GraphBuilder.directed().allowsSelfLoops(true).build()
        cfg.nodes().addAll(this.cfg.nodes())
        cfg.edges().addAll(this.cfg.edges())
        return cfg
    }

    fun replaceNode(oriNode: BlockNode, newNode: BlockNode) {

        val pres = LinkedHashSet<BlockNode>()
        val sucss = LinkedHashSet<BlockNode>()

        this.predecessors(oriNode).forEach { pres.add(it) }
        this.successors(oriNode).forEach { sucss.add(it) }

        this.cfg.addNode(newNode)

        pres.forEach {
            this.cfg.removeEdge(it, oriNode)
            this.cfg.putEdge(it, newNode)
        }

        sucss.forEach {
            this.cfg.removeEdge(oriNode, it)
            this.cfg.putEdge(newNode, it)
        }

        this.cfg.removeNode(oriNode)

        if (oriNode.value.addr == newNode.value.addr) {
            this.blockNodes[oriNode.value.addr] = newNode
        }
    }

}
