package io.vlinx.image.analyzer.ir0.analysis

import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.AppOptions
import io.vlinx.image.analyzer.ir0.variable.Parameter
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.*
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.data.*
import io.vlinx.image.analyzer.ir0.insn.*
import io.vlinx.image.analyzer.ir0.operand.*
import io.vlinx.image.analyzer.util.ExceptionUtils
import io.vlinx.image.analyzer.util.InsnUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import kotlin.collections.ArrayList
import kotlin.collections.HashSet
import kotlin.collections.LinkedHashMap
import kotlin.system.exitProcess


/**
 * AArch64 (ARM64) 架构的代码分析器
 *
 * 参照 Amd64CodeAnalyzer，实现 ARM64 指令集的 CFG 构建、数据流分析、控制流分析。
 *
 * GraalVM Native Image AArch64 寄存器约定:
 *   - x27: heap base register (bias, 类似 amd64 的 r14)
 *   - x28: thread-local allocation buffer register (TLAB, 类似 amd64 的 r15)
 *   - x0-x7: 参数寄存器 (AAPCS64)
 *   - x0: 返回值寄存器
 *   - x29: frame pointer (fp)
 *   - x30: link register (lr)
 *   - sp: stack pointer
 *
 * @author vlinx <vlinx@vlinx.io>
 */

class Aarch64CodeAnalyzer(override val options: AnalysisOptions, val method: Method) : ICodeAnalyzer {

    private val continueRoutes = HashMap<Route, Int>()
    private val latchRoutes = HashMap<Route, Int>()

    companion object {

        // ===== 条件分支指令 =====

        // 等于 (Z=1)
        val BCC_EQUAL = arrayOf("b.eq")

        // 不等于 (Z=0)
        val BCC_NOT_EQUAL = arrayOf("b.ne")

        // 小于: b.lt(有符号), b.lo/b.cc(无符号)
        val BCC_LESS = arrayOf("b.lt", "b.lo", "b.cc")

        // 小于等于: b.le(有符号), b.ls(无符号)
        val BCC_LESS_EQUAL = arrayOf("b.le", "b.ls")

        // 大于: b.gt(有符号), b.hi(无符号)
        val BCC_GREAT = arrayOf("b.gt", "b.hi")

        // 大于等于: b.ge(有符号), b.hs/b.cs(无符号)
        val BCC_GREAT_EQUAL = arrayOf("b.ge", "b.hs", "b.cs")

        val BCC_NORMAL_CONDITIONS = arrayOf(
            *BCC_EQUAL,
            *BCC_NOT_EQUAL,
            *BCC_LESS,
            *BCC_LESS_EQUAL,
            *BCC_GREAT,
            *BCC_GREAT_EQUAL
        )

        // 所有条件分支助记符
        val BCC_MNEMONICS = arrayOf(
            "b.eq", "b.ne",
            "b.lt", "b.lo", "b.cc",
            "b.le", "b.ls",
            "b.gt", "b.hi",
            "b.ge", "b.hs", "b.cs",
            "b.mi", "b.pl",
            "b.vs", "b.vc",
            "b.al",
        )

        // 所有跳转指令 (无条件 + 条件)
        val BRANCH_MNEMONICS = arrayOf(
            *BCC_MNEMONICS,
            "b"
        )

        // 64位通用寄存器
        val X_REGISTERS = (0..30).map { "x$it" }

        // 32位通用寄存器 (64位寄存器的低32位)
        val W_REGISTERS = (0..30).map { "w$it" }

        // 浮点/SIMD寄存器
        val D_REGISTERS = (0..31).map { "d$it" }
        val S_REGISTERS = (0..31).map { "s$it" }
        val Q_REGISTERS = (0..31).map { "q$it" }

        val DATA_REGISTERS = mutableListOf<String>().apply {
            addAll(X_REGISTERS)
            addAll(W_REGISTERS)
            addAll(D_REGISTERS)
            addAll(S_REGISTERS)
            addAll(Q_REGISTERS)
            // x29(fp) 在 NativeImage 中也可以作为数据寄存器使用
            // 注意：x29 和 x30 已经在 X_REGISTERS 中
        }

        val FLOAT_REGISTERS = mutableListOf<String>().apply {
            addAll(D_REGISTERS)
            addAll(S_REGISTERS)
        }

        val FLOAT_COMMANDS = listOf(
            "fmov", "fcvt", "fcvtzs", "fcvtzu", "scvtf", "ucvtf",
            "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt",
            "fcmp", "fccmp"
        )

        // GraalVM Native Image AArch64 特殊寄存器
        val BIAS_REGISTER = "x27"       // heap base (对应 amd64 的 r14)
        val TLAB_REGISTER = "x28"       // thread-local (对应 amd64 的 r15)
        val STACK_REGISTER = "sp"
        val IP_REGISTER = "pc"
        val RET_REGISTER = "x0"
    }

    override val dataRegisters: List<String> = DATA_REGISTERS

    override val floatRegisters: List<String> = FLOAT_REGISTERS

    override val floatCommands: List<String> = FLOAT_COMMANDS

    // AAPCS64: x0-x7 整数参数, d0-d7 浮点参数
    override val paramRegisters = mutableListOf(
        "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7",
        "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"
    )

    override val specialRegisters = mutableListOf(STACK_REGISTER, IP_REGISTER, "xzr", "wzr")
    override val zeroRegisters = listOf("wzr", "xzr")

    override val biasRegister = BIAS_REGISTER
    override val tlabRegister = TLAB_REGISTER
    override val stackRegister: String = STACK_REGISTER
    override val ipRegister: String = IP_REGISTER
    override val retRegister: String = RET_REGISTER

    override var regParamsSize: Int = 8
    override var regFloatParamsSize: Int = 8

    private val nodes = LinkedHashSet<BlockNode>()

    // 记录 adrp 指令结果，用于与后续 add 组合 (PC-relative 寻址)
    private val adrpResults = HashMap<String, Long>()

    // ===== 分析主流程 =====

    override fun analyze() {
        createCFG()

        if (!options.parseMethodInvoke) {
            return
        }

        reArrageBlocks()
        optimizeBlocks()
        optimizeBlocks()
        findTerminalNode()
        method.removeUnconnectedNodes()

        if (options.cfgFilePath.isNotBlank()) {
            method.exportCFG(options.cfgFilePath)
        }

        findLoop()

        // 循环体中的寄存器值来自上一次迭代，不应使用循环前的常量值
        // 在循环检测之后、控制流结构化之前，对循环体block重新分析
        reprocessLoopBodies()

        if (options.processIfAndWhile) {
            processWhile()
            processIf()
            createRoute()
        }

        calcDiffVars()
        extractRegisterAssigns()
        eliminateRedundantAssigns()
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
        // 先收集到列表，避免 WhileBlockNode 构造时修改图导致 ConcurrentModification
        val loopHeaders = method.getCFGNodes().filter { it.loopHeader }.toList()
        for (header in loopHeaders) {
            // 检查该节点是否仍在图中（可能已被前一个循环的处理替换掉）
            if (!method.getCFGNodes().contains(header)) {
                continue
            }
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

        for (i in size - 2 downTo 0) {
            val currentNode = values.elementAt(i)
            val nextNode = values.elementAt(i + 1)

            val startAddr = currentNode.value.addr
            val endAddr = currentNode.value.lastInsn()?.addr ?: continue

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

        if (set.isEmpty()) {
            if (currentNode.value.insns.filter { !it.removable }.isEmpty()) {
                method.removeCFGNode(currentNode)
                return
            }
        }

        set.forEach {
            if (it.value.removable) {
                method.removeEdge(currentNode, it)
                // 重定向到可移除块的后继节点（跳过safepoint等透明块）
                val redirectTargets = findNonRemovableSuccessors(it, HashSet())
                for (target in redirectTargets) {
                    method.putEdge(currentNode, target)
                }
                if (currentNode.value.lastInsn() is IfInsn) {
                    val ifInsn = currentNode.value.lastInsn() as IfInsn
                    if (ifInsn.target == it.value.addr) {
                        if (redirectTargets.isEmpty()) {
                            ifInsn.removable = true
                        } else {
                            // 更新IfInsn目标到重定向后的块
                            ifInsn.target = redirectTargets.first().value.addr
                        }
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

    /**
     * 沿着 removable 块链追踪，找到第一层非 removable 后继节点
     * 用于在 optimizeBlocks 中将边重定向到 safepoint 等透明块的实际目标
     */
    private fun findNonRemovableSuccessors(node: BlockNode, visited: HashSet<Long>): List<BlockNode> {
        if (!visited.add(node.value.addr)) return emptyList()
        val result = mutableListOf<BlockNode>()
        for (succ in method.successors(node)) {
            if (succ.value.removable) {
                result.addAll(findNonRemovableSuccessors(succ, visited))
            } else {
                result.add(succ)
            }
        }
        return result
    }

    private fun confusedStatusCheck(ifInsn: IfInsn, currentNode: BlockNode): Boolean {
        // ARM64 上类似于 tst + b.ne 的 confused status check pattern
        if (ifInsn.cmpInsn != null
            && ifInsn.cmpInsn.opcode == "tst"
            && (dataRegisters.contains(ifInsn.cmpInsn.leftStmt.toString()))
        ) {
            if (ifInsn.cmpInsn.rightStmt.toString() == "2") {
                val targetBlock = method.getBlockNode(ifInsn.target)?.value ?: return false
                if (targetBlock.insns.size != 2) {
                    return false
                }

                if (targetBlock.lastInsn() is IfInsn) {
                    val lastIf = targetBlock.lastInsn() as IfInsn
                    val cmp = lastIf.cmpInsn ?: return false
                    if (cmp.opcode == "tst" && dataRegisters.contains(cmp.leftStmt.toString()) && cmp.rightStmt.toString() == "1") {
                        method.removeEdge(currentNode, method.getBlockNode(ifInsn.target)!!)
                        ifInsn.removable = true
                        return true
                    }
                }
            }
        }

        return false
    }

    private fun bccToIf(block: Block, jccInsn: JccInsn, cmpInsn: CmpInsn) {
        var symbol = ""

        var leftStmt: Any? = cmpInsn.leftStmt
        var leftValue = cmpInsn.leftValue
        var rightStmt: Any? = cmpInsn.rightStmt
        var rightValue = cmpInsn.rightValue

        symbol =
            if (BCC_EQUAL.contains(jccInsn.opcode)) {
                "=="
            } else if (BCC_NOT_EQUAL.contains(jccInsn.opcode)) {
                "!="
            } else if (BCC_GREAT.contains(jccInsn.opcode)) {
                ">"
            } else if (BCC_GREAT_EQUAL.contains(jccInsn.opcode)) {
                ">="
            } else if (BCC_LESS.contains(jccInsn.opcode)) {
                "<"
            } else if (BCC_LESS_EQUAL.contains(jccInsn.opcode)) {
                "<="
            } else {
                ""
            }

        // tst 指令等价于 AND 操作，与 x86 的 test 一致
        if (cmpInsn.opcode == "tst") {
            leftStmt = Expression(leftStmt, "&", rightStmt)
            rightStmt = 0
        }

        if (symbol.isEmpty()) {
            throw Exception("Invalid bcc insn: ${jccInsn.opcode}")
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

        block.removeLastInsn()
        block.removeLastInsn()
        block.addInsn(ifInsn)
    }

    // ===== 指令跳过逻辑 =====

    private fun shouldSkip(insn: CsInsn, prevInsn: CsInsn?, block: Block): Boolean {

        val skipRegisters = listOf<String>(this.stackRegister, this.biasRegister, this.tlabRegister)

        // nop, brk (debug break), hint (prefetch hint), dmb/dsb/isb (memory barriers), prfm (prefetch memory)
        if (insn.mnemonic == "nop" || insn.mnemonic == "brk" || insn.mnemonic == "hint"
            || insn.mnemonic == "dmb" || insn.mnemonic == "dsb" || insn.mnemonic == "isb"
            || insn.mnemonic == "prfm"
        ) {
            return true
        }

        val ops = getOpStrs(insn, block)

        // 栈指针操作: sub sp, sp, #N / add sp, sp, #N
        if (insn.mnemonic == "sub" || insn.mnemonic == "add") {
            if (ops.isNotEmpty() && ops[0] == this.stackRegister) {
                return true
            }
        }

        // 帧指针操作: mov x29, sp / add x29, sp, #0
        if (insn.mnemonic == "mov" || insn.mnemonic == "add") {
            if (ops.isNotEmpty() && ops[0] == "x29" && ops.any { it == this.stackRegister }) {
                return true
            }
        }

        // stp x29, x30, [sp, #-N]! → 函数序言 (保存 fp/lr)
        if (insn.mnemonic == "stp") {
            if (ops.size >= 2 && ops[0] == "x29" && ops[1] == "x30") {
                return true
            }
            // stp 其他寄存器到栈上也属于 callee-save，可以跳过
            if (ops.size >= 3) {
                val memOp = ops.last()
                if (memOp.contains(this.stackRegister)) {
                    return true
                }
            }
        }

        // ldp x29, x30, [sp], #N → 函数尾声 (恢复 fp/lr)
        if (insn.mnemonic == "ldp") {
            if (ops.size >= 2 && ops[0] == "x29" && ops[1] == "x30") {
                return true
            }
            // ldp 从栈上恢复也属于 callee-save 恢复
            if (ops.size >= 3) {
                val memOp = ops.last()
                if (memOp.contains(this.stackRegister)) {
                    return true
                }
            }
        }

        // 条件分支指令: 如果前一条指令操作 TLAB 寄存器，则跳过
        if (BCC_MNEMONICS.contains(insn.mnemonic) && prevInsn != null) {
            if (prevInsn.opStr.contains(this.tlabRegister)) {
                return true
            }
        }

        // str 到 TLAB 特定偏移: str wN, [x28, #0x28]
        if (insn.mnemonic == "str") {
            if (insn.opStr.contains("[${this.tlabRegister}")) {
                // TLAB top 更新
                return true
            }
        }

        // ldp/stp 涉及 TLAB 寄存器: ldp x2, x1, [x28, #0x20]
        if (insn.mnemonic == "ldp" || insn.mnemonic == "stp") {
            if (insn.opStr.contains(this.tlabRegister)) {
                return true
            }
        }

        // cmp 与 TLAB 相关的比较: 如 cmp xN, x28
        if (insn.mnemonic == "cmp") {
            val rawOps = insn.opStr.split(',').map { it.trim() }
            if (rawOps.any { it == this.tlabRegister }) {
                return true
            }
        }

        // 只有当目标寄存器 (ops[0]) 是 skip register 时才跳过
        // 当 biasRegister/tlabRegister 出现在源操作数位置 (ops[1]+) 时，
        // 只有 "add xN, x27, xM, lsl #N" 模式（堆地址计算）不跳过，其他跳过
        if (ops.isNotEmpty()) {
            if (skipRegisters.contains(ops[0])) {
                return true
            }
            // 检查源操作数中是否包含 skip registers（精确匹配或在方括号内存操作数中出现）
            val hasSkipInSource = (1 until ops.size).any { i ->
                val op = ops[i]
                skipRegisters.contains(op) || skipRegisters.any { reg -> op.startsWith("[") && op.contains(reg) }
            }
            if (hasSkipInSource) {
                // 只允许 add xN, x27, xM [lsl #N] 堆地址计算模式通过
                if (insn.mnemonic == "add" && ops.size >= 3
                    && ops[1] == biasRegister
                    && !skipRegisters.contains(ops[0])
                ) {
                    // 这是堆地址计算，不跳过
                } else if (
                    // 允许 ldr/str 从/到栈上 [sp+offset] 的操作通过
                    // 这些是编译器用于跨函数调用保存/恢复寄存器值的指令，
                    // 对数据流追踪至关重要（如 System.out/System.err 的区分）
                    (insn.mnemonic.startsWith("ldr") || insn.mnemonic.startsWith("str")
                            || insn.mnemonic == "ldur" || insn.mnemonic == "stur")
                    && ops.size >= 2
                    && ops.last().startsWith("[${stackRegister}")
                    && !skipRegisters.contains(ops[0])
                ) {
                    // 栈上值的保存/加载，不跳过
                } else {
                    return true
                }
            }
        }

        return false
    }

    // ===== CFG 构建 =====

    private fun createCFG() {
        val addr = method.getAsmInsnByIndex(0)!!.address
        val root = BlockNode(Block(method, addr))
        method.root = root
        if (root.value.method.javaMain) {
            val instanceInfo = InstanceInfo(0, 0, "[Ljava/lang/String;")
            // AAPCS64: 第一个参数在 x0
            root.value.setContainerValue(Register("x0", root.value), instanceInfo)
        }
        createCFG(root, 0)
    }

    private fun createCFG(blockNode: BlockNode, startIndex: Int) {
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
        route.add(method.root)
        nodes.add(method.root)
        method.successors(method.root).forEach {
            findLoop(method.root, it, route)
        }
        route.remove(method.root)
    }

    private fun findLoop(
        inputNode: BlockNode,
        currentNode: BlockNode,
        route: ArrayList<BlockNode>,
    ) {
        currentNode.inputs.add(inputNode)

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

        nodes.add(currentNode)
        route.add(currentNode)

        val set = LinkedHashSet<BlockNode>()
        set.addAll(method.successors(currentNode))

        for (child in set) {
            findLoop(currentNode, child, route)
        }

        route.remove(currentNode)
    }

    // ===== 循环体重新分析 =====

    private fun reprocessLoopBodies() {
        for (node in nodes) {
            if (!node.loopHeader) continue
            for ((inputNode, loopRoute) in node.loopRoutes) {
                for (bodyNode in loopRoute) {
                    if (bodyNode == node) continue // 跳过循环头本身
                    reprocessLoopBodyBlock(bodyNode)
                }
            }
            // 同时重新处理循环头block中的比较指令，使其使用符号化的寄存器引用
            reprocessLoopHeaderBlock(node)
        }
    }

    /**
     * 重新处理循环体block中的AssignInsn指令。
     * 清除该block中被赋值的寄存器的containerValues，然后重新调用对应的指令处理器，
     * 使得值表达式中包含寄存器名（符号引用）而非展开后的常量。
     */
    private fun reprocessLoopBodyBlock(blockNode: BlockNode) {
        val block = blockNode.value

        // 收集循环体中被赋值的寄存器（循环变量寄存器）
        val loopVariantRegs = HashSet<String>()
        // 收集循环体中被写入的栈变量（通过str指令存储的循环变量）
        val loopVariantVars = HashSet<String>()
        for (insn in block.insns) {
            if (insn is AssignInsn) {
                if (insn.variable is Register) {
                    loopVariantRegs.add(insn.variable.toString())
                } else if (insn.variable is Variable) {
                    loopVariantVars.add(insn.variable.toString())
                }
            }
        }

        if (loopVariantRegs.isEmpty() && loopVariantVars.isEmpty()) return

        // 标记此block在循环体内，防止寄存器赋值被消除
        block.inLoop = true

        // 清除循环变量寄存器和栈变量的containerValues
        block.clearRegisterContainerValues(loopVariantRegs)
        block.clearRegisterContainerValues(loopVariantVars)

        // 启用循环重分析模式：防止Expression值的传递展开，保持直接寄存器依赖
        block.loopReprocessing = true

        // 重新构建指令列表
        val oldInsns = ArrayList(block.insns)
        block.insns.clear()

        for (insn in oldInsns) {
            if (insn is AssignInsn && insn.oriInsn != null) {
                val csInsn = insn.oriInsn
                block.addInsn(BasicInsn(csInsn.address, csInsn.mnemonic, csInsn.opStr))

                try {
                    when (csInsn.mnemonic) {
                        // 数据传输
                        "mov", "fmov" -> handle_mov(block, csInsn)
                        "movz" -> handle_movz(block, csInsn)
                        "movk" -> handle_movk(block, csInsn)
                        "movn" -> handle_movn(block, csInsn)

                        // 算术/逻辑运算
                        "add", "adds" -> handle_alu3(block, csInsn, "+")
                        "sub", "subs" -> handle_alu3(block, csInsn, "-")
                        "mul" -> handle_alu3(block, csInsn, "*")
                        "madd" -> handle_madd(block, csInsn)
                        "msub" -> handle_msub(block, csInsn)
                        "sdiv", "udiv" -> handle_alu3(block, csInsn, "/")
                        "and", "ands" -> handle_alu3(block, csInsn, "&")
                        "orr" -> handle_alu3(block, csInsn, "|")
                        "eor" -> handle_alu3(block, csInsn, "^")
                        "lsl" -> handle_alu3(block, csInsn, "<<")
                        "lsr", "asr" -> handle_alu3(block, csInsn, ">>")
                        "neg" -> handle_neg(block, csInsn)

                        // 浮点运算
                        "fadd" -> handle_alu3(block, csInsn, "+")
                        "fsub" -> handle_alu3(block, csInsn, "-")
                        "fmul" -> handle_alu3(block, csInsn, "*")
                        "fdiv" -> handle_alu3(block, csInsn, "/")

                        // 符号/零扩展
                        "sxtw", "sxth", "sxtb", "uxtw", "uxth", "uxtb" -> handle_ext(block, csInsn)

                        // 浮点转换
                        "fcvt", "fcvtzs", "fcvtzu", "scvtf", "ucvtf" -> handle_mov(block, csInsn)

                        // 内存加载
                        "ldr", "ldrsw", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldur" -> handle_ldr(block, csInsn)

                        // 内存存储
                        "str", "strb", "strh", "stur" -> handle_str(block, csInsn)

                        // PC 相对寻址
                        "adrp" -> handle_adrp(block, csInsn)
                        "adr" -> handle_adr(block, csInsn)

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
                // 但保留语义对象（字符串、堆实例等），只替换数值常量和表达式
                for ((param, oldValue) in insn.paramMap) {
                    if (param.location is RegOperand) {
                        val regName = (param.location as RegOperand).topReg
                        if (loopVariantRegs.contains(regName)) {
                            // 保留语义对象（字符串、InstanceInfo、ClassInstanceInfo等）
                            if (oldValue is InstanceInfo || oldValue is ClassInstanceInfo) continue
                            val oldStr = oldValue?.toString() ?: ""
                            if (oldStr.startsWith("\"") || oldStr.contains("@0x")) continue

                            val newValue = block.getContainerValue(regName)
                            if (newValue != null) {
                                insn.paramMap[param] = newValue
                            } else {
                                // containerValue为空（被清除且未重新赋值），使用寄存器名作为符号引用
                                insn.paramMap[param] = regName
                            }
                        }
                    }
                }
                block.addInsn(insn)
            } else {
                // CmpInsn等保持不变
                block.addInsn(insn)
            }
        }

        // 重置循环重分析标记
        block.loopReprocessing = false
    }

    /**
     * 重新处理循环头block中的指令，使其使用符号化的寄存器引用。
     * ARM64 编译器可能将循环体的算术指令（如fibonacci的add、counter的add）
     * 放在循环头block中（而非单独的body block），因此需要像body block一样完整重处理。
     */
    private fun reprocessLoopHeaderBlock(headerNode: BlockNode) {
        val block = headerNode.value

        // 收集所有循环体中被赋值的寄存器和栈变量（包括头部自身）
        val loopVariantRegs = HashSet<String>()
        val loopVariantVars = HashSet<String>()
        for ((_, loopRoute) in headerNode.loopRoutes) {
            for (bodyNode in loopRoute) {
                for (insn in bodyNode.value.insns) {
                    if (insn is AssignInsn) {
                        if (insn.variable is Register) {
                            loopVariantRegs.add(insn.variable.toString())
                        } else if (insn.variable is Variable) {
                            loopVariantVars.add(insn.variable.toString())
                        }
                    }
                }
            }
        }
        // 也收集头部block自身的赋值
        for (insn in block.insns) {
            if (insn is AssignInsn) {
                if (insn.variable is Register) {
                    loopVariantRegs.add(insn.variable.toString())
                } else if (insn.variable is Variable) {
                    loopVariantVars.add(insn.variable.toString())
                }
            }
        }

        if (loopVariantRegs.isEmpty() && loopVariantVars.isEmpty()) return

        // 标记循环体内
        block.inLoop = true

        // 清除循环变量寄存器和栈变量的containerValues
        block.clearRegisterContainerValues(loopVariantRegs)
        block.clearRegisterContainerValues(loopVariantVars)

        // 启用循环重分析模式
        block.loopReprocessing = true

        // 重新处理头部block中的所有指令
        val oldInsns = ArrayList(block.insns)
        block.insns.clear()

        for (insn in oldInsns) {
            if (insn is IfInsn && insn.cmpInsn?.oriInsn != null) {
                // 从cmpInsn的原始汇编指令重新解析比较操作数
                val cmpCsInsn = insn.cmpInsn.oriInsn
                val opStrs = getOpStrs(cmpCsInsn, block)
                if (opStrs.size >= 2) {
                    try {
                        val newLeft = DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, cmpCsInsn).value
                        val newRight = DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, cmpCsInsn).value
                        insn.leftStmt = newLeft
                        insn.rightStmt = newRight
                    } catch (_: Throwable) {
                        // 解析失败时保持原值不变
                    }
                }
                block.addInsn(insn)
            } else if (insn is AssignInsn && insn.oriInsn != null) {
                val csInsn = insn.oriInsn
                block.addInsn(BasicInsn(csInsn.address, csInsn.mnemonic, csInsn.opStr))
                try {
                    when (csInsn.mnemonic) {
                        // 数据传输
                        "mov", "fmov" -> handle_mov(block, csInsn)
                        "movz" -> handle_movz(block, csInsn)
                        "movk" -> handle_movk(block, csInsn)
                        "movn" -> handle_movn(block, csInsn)

                        // 算术/逻辑运算
                        "add", "adds" -> handle_alu3(block, csInsn, "+")
                        "sub", "subs" -> handle_alu3(block, csInsn, "-")
                        "mul" -> handle_alu3(block, csInsn, "*")
                        "madd" -> handle_madd(block, csInsn)
                        "msub" -> handle_msub(block, csInsn)
                        "sdiv", "udiv" -> handle_alu3(block, csInsn, "/")
                        "and", "ands" -> handle_alu3(block, csInsn, "&")
                        "orr" -> handle_alu3(block, csInsn, "|")
                        "eor" -> handle_alu3(block, csInsn, "^")
                        "lsl" -> handle_alu3(block, csInsn, "<<")
                        "lsr", "asr" -> handle_alu3(block, csInsn, ">>")
                        "neg" -> handle_neg(block, csInsn)

                        // 浮点运算
                        "fadd" -> handle_alu3(block, csInsn, "+")
                        "fsub" -> handle_alu3(block, csInsn, "-")
                        "fmul" -> handle_alu3(block, csInsn, "*")
                        "fdiv" -> handle_alu3(block, csInsn, "/")

                        // 符号/零扩展
                        "sxtw", "sxth", "sxtb", "uxtw", "uxth", "uxtb" -> handle_ext(block, csInsn)

                        // 浮点转换
                        "fcvt", "fcvtzs", "fcvtzu", "scvtf", "ucvtf" -> handle_mov(block, csInsn)

                        // 内存加载
                        "ldr", "ldrsw", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldur" -> handle_ldr(block, csInsn)

                        // 内存存储
                        "str", "strb", "strh", "stur" -> handle_str(block, csInsn)

                        // PC 相对寻址
                        "adrp" -> handle_adrp(block, csInsn)
                        "adr" -> handle_adr(block, csInsn)

                        else -> {
                            block.removeLastInsn()
                            block.addInsn(insn)
                        }
                    }
                } catch (_: Throwable) {
                    block.removeLastInsn()
                    block.addInsn(insn)
                }
            } else if (insn is CallInsn) {
                // 更新CallInsn参数中的循环变量寄存器值
                // 但保留语义对象（字符串、堆实例等），只替换数值常量和表达式
                for ((param, oldValue) in insn.paramMap) {
                    if (param.location is RegOperand) {
                        val regName = (param.location as RegOperand).topReg
                        if (loopVariantRegs.contains(regName)) {
                            // 保留语义对象
                            if (oldValue is InstanceInfo || oldValue is ClassInstanceInfo) continue
                            val oldStr = oldValue?.toString() ?: ""
                            if (oldStr.startsWith("\"") || oldStr.contains("@0x")) continue

                            val newValue = block.getContainerValue(regName)
                            if (newValue != null) {
                                insn.paramMap[param] = newValue
                            } else {
                                insn.paramMap[param] = regName
                            }
                        }
                    }
                }
                block.addInsn(insn)
            } else {
                block.addInsn(insn)
            }
        }

        // 重置循环重分析标记
        block.loopReprocessing = false
    }

    // ===== 指令分析与分派 =====

    override fun analyzeAsmInsns(blockNode: BlockNode, processNewBlock: Boolean) {

        val block = blockNode.value

        for (i in blockNode.value.asmIndex until method.getAsmInsnsSize()) {
            val insn = method.getAsmInsnByIndex(i)!!
            if (AppOptions.debug && options.parseMethodInvoke) {
                Logger.DEBUG("Analyze: ${InsnUtils.insnToStr(insn)}")
            }
            method.getAsmInsnByIndex(i + 1)?.let { block.ip = it.address }

            var prevInsn: CsInsn? = null
            if (i > 0) {
                prevInsn = method.getAsmInsnByIndex(i - 1)!!
            }

            try {
                if (shouldSkip(insn, prevInsn, block)) {
                    continue
                }

                block.addInsn(BasicInsn(insn.address, insn.mnemonic, insn.opStr))

                var matched = true

                when (insn.mnemonic) {
                    // ===== 算术/逻辑运算 =====
                    "sub", "subs" -> handle_alu3(block, insn, "-")
                    "add", "adds" -> handle_alu3(block, insn, "+")
                    "mul" -> handle_alu3(block, insn, "*")
                    "madd" -> handle_madd(block, insn)
                    "msub" -> handle_msub(block, insn)
                    "sdiv" -> handle_alu3(block, insn, "/")
                    "udiv" -> handle_alu3(block, insn, "/")
                    "and", "ands" -> handle_alu3(block, insn, "&")
                    "orr" -> handle_alu3(block, insn, "|")
                    "eor" -> handle_alu3(block, insn, "^")
                    "lsl" -> handle_alu3(block, insn, "<<")
                    "lsr" -> handle_alu3(block, insn, ">>")
                    "asr" -> handle_alu3(block, insn, ">>")
                    "neg" -> handle_neg(block, insn)

                    // ===== 浮点运算 =====
                    "fadd" -> handle_alu3(block, insn, "+")
                    "fsub" -> handle_alu3(block, insn, "-")
                    "fmul" -> handle_alu3(block, insn, "*")
                    "fdiv" -> handle_alu3(block, insn, "/")

                    // ===== 数据传输 =====
                    "mov" -> handle_mov(block, insn)
                    "fmov" -> handle_mov(block, insn)
                    "movz" -> handle_movz(block, insn)
                    "movk" -> handle_movk(block, insn)
                    "movn" -> handle_movn(block, insn)

                    // ===== 符号/零扩展 =====
                    "sxtw" -> handle_ext(block, insn)
                    "sxth" -> handle_ext(block, insn)
                    "sxtb" -> handle_ext(block, insn)
                    "uxtw" -> handle_ext(block, insn)
                    "uxth" -> handle_ext(block, insn)
                    "uxtb" -> handle_ext(block, insn)

                    // ===== 浮点转换 =====
                    "fcvt" -> handle_mov(block, insn)
                    "fcvtzs" -> handle_mov(block, insn)
                    "fcvtzu" -> handle_mov(block, insn)
                    "scvtf" -> handle_mov(block, insn)
                    "ucvtf" -> handle_mov(block, insn)

                    // ===== 内存加载 =====
                    "ldr" -> handle_ldr(block, insn)
                    "ldrsw" -> handle_ldr(block, insn)
                    "ldrb" -> handle_ldr(block, insn)
                    "ldrh" -> handle_ldr(block, insn)
                    "ldrsb" -> handle_ldr(block, insn)
                    "ldrsh" -> handle_ldr(block, insn)
                    "ldur" -> handle_ldr(block, insn)

                    // ===== 内存存储 =====
                    "str" -> handle_str(block, insn)
                    "strb" -> handle_str(block, insn)
                    "strh" -> handle_str(block, insn)
                    "stur" -> handle_str(block, insn)

                    // ===== PC 相对寻址 =====
                    "adrp" -> handle_adrp(block, insn)
                    "adr" -> handle_adr(block, insn)

                    // ===== 调用 =====
                    "bl" -> handle_bl(block, insn)
                    "blr" -> handle_blr(block, insn)

                    // ===== 比较 =====
                    "cmp" -> handle_cmp(block, insn)
                    "cmn" -> handle_cmp(block, insn)
                    "tst" -> handle_cmp(block, insn)
                    "ccmp" -> { /* 条件比较，暂时跳过 */ }

                    // ===== 无条件分支 =====
                    "b" -> {
                        val targetAddr = handle_branch(block, insn)
                        if (targetAddr != -1L) {
                            val targetIndex = method.getIndexOfAsmInsn(targetAddr)
                            if (processNewBlock) {
                                enterNewBlock(blockNode, targetIndex)
                            }
                            break
                        }
                    }

                    // ===== 间接跳转 =====
                    "br" -> {
                        // br xN - 间接跳转，目前难以静态分析目标
                        block.removeLastInsn()
                        block.addInsn(JmpInsn(insn.address, -1L))
                        break
                    }

                    // ===== 返回 =====
                    "ret" -> {
                        handle_ret(block, insn)
                        break
                    }

                    // ===== compare and branch =====
                    "cbz" -> {
                        val targetAddr = handle_cbz_cbnz(block, insn, "==")
                        if (targetAddr != -1L) {
                            if (processNewBlock) {
                                splitBlocks(blockNode, i, targetAddr)
                            }
                            break
                        }
                    }

                    "cbnz" -> {
                        val targetAddr = handle_cbz_cbnz(block, insn, "!=")
                        if (targetAddr != -1L) {
                            if (processNewBlock) {
                                splitBlocks(blockNode, i, targetAddr)
                            }
                            break
                        }
                    }

                    // ===== test bit and branch =====
                    "tbz" -> {
                        val targetAddr = handle_tbz_tbnz(block, insn, "==")
                        if (targetAddr != -1L) {
                            if (processNewBlock) {
                                splitBlocks(blockNode, i, targetAddr)
                            }
                            break
                        }
                    }

                    "tbnz" -> {
                        val targetAddr = handle_tbz_tbnz(block, insn, "!=")
                        if (targetAddr != -1L) {
                            if (processNewBlock) {
                                splitBlocks(blockNode, i, targetAddr)
                            }
                            break
                        }
                    }

                    else -> {
                        matched = false
                    }
                }

                if (matched) {
                    continue
                }

                // 条件分支: b.eq, b.ne, etc.
                if (BCC_MNEMONICS.contains(insn.mnemonic)) {
                    val targetAddr = handle_bcc(block, insn, i)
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

    // ===== ARM64 三操作数 ALU 指令 =====
    // add x0, x1, x2  → x0 = x1 + x2
    // add x0, x1, #0x10 → x0 = x1 + 0x10
    // 也支持两操作数形式

    private fun handle_alu3(block: Block, insn: CsInsn, symbol: String) {
        val opStrs = getOpStrs(insn, block)

        if (opStrs.size == 3) {
            // 三操作数: dst = src1 op src2
            val dst = opStrs[0]
            val src1 = opStrs[1]
            val src2 = opStrs[2]

            // 检测 ARM64 压缩堆地址模式: add xN, x27, xM, lsl #3
            // getOpStrs 已将 "xM, lsl #3" 合并为 "xM lsl #3"
            if (symbol == "+" && (src1 == biasRegister || src2 == biasRegister)) {
                val otherSrc = if (src1 == biasRegister) src2 else src1
                val heapOffset = resolveShiftedOperand(otherSrc, block, insn)
                if (heapOffset != null) {
                    val container = DynamicAsmOpExpression(dst, block, Location.TARGET, insn).value
                    val heapObj = block.method.binaryFile.getInstanceFromHeap(heapOffset)
                    if (heapObj != null) {
                        applyAssign(container, heapObj.value, block, insn)
                        return
                    } else {
                        // 偏移量有效但堆中没有对应对象，存储原始偏移
                        applyAssign(container, heapOffset, block, insn)
                        return
                    }
                }
                // resolveShiftedOperand 返回 null，说明操作数是符号值（实例/表达式）
                // 对于 bias + (instance << 3)，如果 instance 已经是解压后的对象，
                // 则 lsl #3 和 bias 偏移是压缩指针编码的一部分，直接传递原始值
                val parts = otherSrc.trim().split("\\s+".toRegex())
                val baseRegStr = parts[0]
                if (dataRegisters.contains(baseRegStr)) {
                    val baseValue = DynamicAsmOpExpression(baseRegStr, block, Location.SOURCE, insn).value
                    if (baseValue is InstanceInfo || baseValue is ClassInstanceInfo) {
                        val container = DynamicAsmOpExpression(dst, block, Location.TARGET, insn).value
                        applyAssign(container, baseValue, block, insn)
                        return
                    }
                    // 基础值不是实例也不是数值（可能是 Expression 或字符串）
                    // 尝试将 shift 操作应用到符号值上，构建 Expression(baseValue << shiftAmount)
                    if (parts.size >= 2) {
                        val modifier = parts[1].trim().lowercase()
                        val shiftAmount = if (parts.size >= 3) {
                            NumberUtils.toLong(parts[2].removePrefix("#").trim())
                        } else 0L
                        if (modifier in listOf("lsl", "lsr", "asr") && baseValue != null) {
                            val shiftSymbol = when (modifier) {
                                "lsl" -> "<<"
                                "lsr", "asr" -> ">>"
                                else -> "<<"
                            }
                            val shiftedExpr = Expression(mutableListOf(baseValue, shiftSymbol, shiftAmount))
                            val container = DynamicAsmOpExpression(dst, block, Location.TARGET, insn).value
                            // bias + shifted → 对 shifted 进行堆查找
                            applyAssign(container, shiftedExpr, block, insn)
                            return
                        }
                    }
                }
            }

            val container = DynamicAsmOpExpression(dst, block, Location.TARGET, insn).value
            val value1 = DynamicAsmOpExpression(src1, block, Location.SOURCE, insn).value

            // 第三操作数可能带有移位/扩展修饰符 (如 "w0 sxtw", "x2 lsl #3")
            // 先尝试用 resolveShiftedOperand 解析为数值
            val value2 = if (src2.contains(" ")) {
                val resolved = resolveShiftedOperand(src2, block, insn)
                if (resolved != null) {
                    resolved
                } else {
                    // 数值解析失败时，尝试分离修饰符并对符号值应用扩展操作
                    val parts = src2.trim().split("\\s+".toRegex())
                    val baseValue = DynamicAsmOpExpression(parts[0], block, Location.SOURCE, insn).value
                    val modifier = parts[1].trim().lowercase()
                    // 对于 sxtw/uxtw 等扩展修饰符作用于符号值时，保持原值不变
                    // (扩展操作只影响位宽，不改变语义)
                    if (modifier in listOf("sxtw", "uxtw", "sxth", "uxth", "sxtb", "uxtb")) {
                        baseValue
                    } else if (modifier in listOf("lsl", "lsr", "asr") &&
                               (baseValue is InstanceInfo || baseValue is ClassInstanceInfo)) {
                        // 对于已解析的实例/类实例，lsl/lsr/asr 是压缩指针编码操作，
                        // 实例已经被解压，直接传递原始值
                        baseValue
                    } else {
                        DynamicAsmOpExpression(src2, block, Location.SOURCE, insn).value
                    }
                }
            } else {
                DynamicAsmOpExpression(src2, block, Location.SOURCE, insn).value
            }

            // ARM64 compressed klass encoding: 在 sub xN, xN, x27 被跳过后，
            // lsl/lsr 操作会作用于已解析的堆对象，此时应跳过该操作
            if ((symbol == "<<" || symbol == ">>") &&
                (value1 is InstanceInfo || value1 is ClassInstanceInfo)) {
                // 保持原始堆对象值不变，忽略压缩编码的移位操作
                block.lastInsn()?.removable = true
                return
            }

            // 常量折叠: 简化含零操作数的表达式
            // 0 | x = x, 0 + x = x, 0 ^ x = x, 0 * x = 0, 0 & x = 0
            val v1IsZero = (value1 is Long && value1 == 0L) || (value1 is Int && value1 == 0)
            val v2IsZero = (value2 is Long && value2 == 0L) || (value2 is Int && value2 == 0)
            if (v1IsZero) {
                when (symbol) {
                    "+", "|", "^" -> { applyAssign(container, value2, block, insn); return }
                    "*", "&", "<<", ">>" -> { applyAssign(container, 0L, block, insn); return }
                }
            }
            if (v2IsZero) {
                when (symbol) {
                    "+", "-", "|", "^" -> { applyAssign(container, value1, block, insn); return }
                    "*", "&" -> { applyAssign(container, 0L, block, insn); return }
                }
            }

            val items = mutableListOf<Any?>()
            items.add(value1)
            items.add(symbol)
            items.add(value2)

            val expression = Expression(items)
            applyAssign(container, expression, block, insn)
        } else if (opStrs.size == 2) {
            // 两操作数 (少见): dst = dst op src
            val dst = opStrs[0]
            val src = opStrs[1]

            val container = DynamicAsmOpExpression(dst, block, Location.TARGET, insn).value
            val value0 = DynamicAsmOpExpression(dst, block, Location.SOURCE, insn).value
            val value1 = DynamicAsmOpExpression(src, block, Location.SOURCE, insn).value

            // ARM64 compressed klass encoding: 跳过对已解析堆对象的移位操作
            if ((symbol == "<<" || symbol == ">>") &&
                (value0 is InstanceInfo || value0 is ClassInstanceInfo)) {
                block.lastInsn()?.removable = true
                return
            }

            // 常量折叠: 简化含零操作数的表达式 (2-operand)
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
    }

    /**
     * 解析可能带移位修饰符的操作数，返回最终的数值结果。
     * 例如: "x2 lsl #3" 其中 x2=0x4c4fb → 返回 0x4c4fb << 3 = 0x2627d8
     *       "0x100" → 返回 0x100
     *       "x2"（x2=0x4c4fb）→ 返回 0x4c4fb
     * 如果无法解析为数值则返回 null。
     */
    private fun resolveShiftedOperand(opStr: String, block: Block, insn: CsInsn): Long? {
        val parts = opStr.trim().split("\\s+".toRegex())
        val regOrImm = parts[0].trim()

        // 获取基础值
        val baseValue: Long
        if (NumberUtils.isValidLong(regOrImm)) {
            baseValue = NumberUtils.toLong(regOrImm)
        } else if (dataRegisters.contains(regOrImm)) {
            val regValue = block.getContainerValue(Register(regOrImm, block).toString())
            if (regValue != null && NumberUtils.isValidLong(regValue)) {
                baseValue = NumberUtils.toLong(regValue!!)
            } else {
                return null
            }
        } else {
            return null
        }

        // 解析移位修饰符
        if (parts.size >= 2) {
            val shiftType = parts[1].trim().lowercase()
            val shiftAmount = if (parts.size >= 3) {
                NumberUtils.toLong(parts[2].removePrefix("#").trim()).toInt()
            } else {
                0
            }
            return when (shiftType) {
                "lsl" -> baseValue shl shiftAmount
                "lsr" -> baseValue ushr shiftAmount
                "asr" -> baseValue shr shiftAmount
                "sxtw" -> (baseValue.toInt().toLong()) // sign-extend 32 to 64
                "uxtw" -> (baseValue and 0xFFFFFFFFL) // zero-extend 32 to 64
                else -> baseValue
            }
        }

        return baseValue
    }

    // madd x0, x1, x2, x3 → x0 = x1 * x2 + x3
    private fun handle_madd(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size != 4) return

        val container = DynamicAsmOpExpression(opStrs[0], block, Location.TARGET, insn).value
        val v1 = DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, insn).value
        val v2 = DynamicAsmOpExpression(opStrs[2], block, Location.SOURCE, insn).value
        val v3 = DynamicAsmOpExpression(opStrs[3], block, Location.SOURCE, insn).value

        val items = mutableListOf<Any?>()
        items.add(v1)
        items.add("*")
        items.add(v2)
        items.add("+")
        items.add(v3)
        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    // msub x0, x1, x2, x3 → x0 = x3 - x1 * x2
    private fun handle_msub(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size != 4) return

        val container = DynamicAsmOpExpression(opStrs[0], block, Location.TARGET, insn).value
        val v1 = DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, insn).value
        val v2 = DynamicAsmOpExpression(opStrs[2], block, Location.SOURCE, insn).value
        val v3 = DynamicAsmOpExpression(opStrs[3], block, Location.SOURCE, insn).value

        val items = mutableListOf<Any?>()
        items.add(v3)
        items.add("-")
        items.add(v1)
        items.add("*")
        items.add(v2)
        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    // neg x0, x1 → x0 = -x1
    private fun handle_neg(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size != 2) return

        val container = DynamicAsmOpExpression(opStrs[0], block, Location.TARGET, insn).value
        val value = DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, insn).value

        val items = mutableListOf<Any?>()
        items.add(0)
        items.add("-")
        items.add(value)
        val expression = Expression(items)
        applyAssign(container, expression, block, insn)
    }

    // ===== 数据传输指令 =====

    // mov x0, x1 / mov x0, #0x1234
    private fun handle_mov(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val source = opStrs[1]

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value

        if (container == null && target.contains(block.method.analyzer.biasRegister)) {
            block.lastInsn()!!.removable = true
            return
        }

        var value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value
        applyAssign(container, value, block, insn)
    }

    // movz x0, #0x1234, lsl #16 → x0 = 0x1234 << 16
    private fun handle_movz(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val immStr = opStrs[1]
        val immValue = NumberUtils.toLong(immStr)

        // 检查是否有 lsl 移位
        var shift = 0
        if (opStrs.size >= 3) {
            val lslStr = opStrs[2].trim()
            if (lslStr.startsWith("lsl")) {
                val shiftStr = lslStr.removePrefix("lsl").trim().removePrefix("#")
                shift = NumberUtils.toLong(shiftStr).toInt()
            }
        }

        val finalValue = immValue shl shift

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        applyAssign(container, finalValue, block, insn)
    }

    // movk x0, #0x5678, lsl #0 → x0 = (x0 & ~0xffff) | 0x5678
    // movk x0, #0x5678, lsl #16 → x0 = (x0 & ~(0xffff << 16)) | (0x5678 << 16)
    private fun handle_movk(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val immStr = opStrs[1]
        val immValue = NumberUtils.toLong(immStr)

        var shift = 0
        if (opStrs.size >= 3) {
            val lslStr = opStrs[2].trim()
            if (lslStr.startsWith("lsl")) {
                val shiftStr = lslStr.removePrefix("lsl").trim().removePrefix("#")
                shift = NumberUtils.toLong(shiftStr).toInt()
            }
        }

        // 获取当前寄存器值
        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        val currentValue = DynamicAsmOpExpression(target, block, Location.SOURCE, insn).value

        // 如果当前值是数值，直接计算最终值
        if (NumberUtils.isValidLong(currentValue)) {
            val current = NumberUtils.toLong(currentValue!!)
            val mask = (0xFFFFL shl shift).inv()
            val finalValue = (current and mask) or (immValue shl shift)
            // 直接赋值，不进行堆对象查找 (movz+movk 构建的值可能是中间值或非堆地址)
            applyAssign(container, finalValue, block, insn)
        } else {
            // 无法静态解析，保留表达式
            val shiftedImm = immValue shl shift
            val items = mutableListOf<Any?>()
            items.add(currentValue)
            items.add("|")
            items.add(shiftedImm)
            val expression = Expression(items)
            applyAssign(container, expression, block, insn)
        }
    }

    // movn x0, #0x1234 → x0 = ~0x1234
    private fun handle_movn(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val immStr = opStrs[1]
        val immValue = NumberUtils.toLong(immStr)

        var shift = 0
        if (opStrs.size >= 3) {
            val lslStr = opStrs[2].trim()
            if (lslStr.startsWith("lsl")) {
                val shiftStr = lslStr.removePrefix("lsl").trim().removePrefix("#")
                shift = NumberUtils.toLong(shiftStr).toInt()
            }
        }

        val finalValue = (immValue shl shift).inv()
        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        applyAssign(container, finalValue, block, insn)
    }

    // ===== 符号/零扩展: sxtw x0, w1 =====
    private fun handle_ext(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val source = opStrs[1]

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        val value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value
        applyAssign(container, value, block, insn)
    }

    // ===== 内存加载: ldr x0, [x1, #0x10] =====
    private fun handle_ldr(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val source = opStrs[1]

        // ldr 的 source 是内存操作数 [xN, #offset] 或 [xN]
        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value

        if (container == null && target.contains(block.method.analyzer.biasRegister)) {
            block.lastInsn()!!.removable = true
            return
        }

        var value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value

        // 如果 source 是栈变量 (如 [sp, 0x28] → Variable("40"))，
        // 进一步展开：从 containerValues 中查找该栈变量之前被 str 存储的值。
        // 例如: str x2, [sp, 0x28] 后 containerValues["var@[sp40]"] = PrintStream@0x2667b8
        //       ldr x0, [sp, 0x28] 应该将 x0 恢复为 PrintStream@0x2667b8
        if (value is Variable) {
            val storedValue = block.getContainerValue(value.toString())
            if (storedValue != null) {
                value = storedValue
            }
        }

        applyAssign(container, value, block, insn)
    }

    // ===== 内存存储: str x0, [x1, #0x10] (注意: source 在前, target 在后) =====
    private fun handle_str(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        // ARM64 str: str source, [target]
        val source = opStrs[0]
        val target = opStrs[1]

        try {
            val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
            val value = DynamicAsmOpExpression(source, block, Location.SOURCE, insn).value
            applyAssign(container, value, block, insn)
        } catch (e: AnalyzerException) {
            // str 到复杂内存地址 (如实例字段)，标记为可移除
            block.lastInsn()?.removable = true
        }
    }

    // ===== PC 相对寻址 =====

    // adrp x0, #0x12000 → x0 = page-aligned address
    private fun handle_adrp(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val pageAddr = NumberUtils.toLong(opStrs[1])

        // 保存 adrp 结果，后续 add 可能会使用
        adrpResults[target] = pageAddr

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        applyAssign(container, pageAddr, block, insn)
    }

    // adr x0, #0x12345 → x0 = exact address
    private fun handle_adr(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val target = opStrs[0]
        val addr = NumberUtils.toLong(opStrs[1])

        val container = DynamicAsmOpExpression(target, block, Location.TARGET, insn).value
        handleHeapObjectAssign(target, addr, block, insn)
    }

    // ===== 调用指令 =====

    // bl #0x12345 → call 0x12345
    private fun handle_bl(block: Block, insn: CsInsn) {
        if (!options.parseMethodInvoke) {
            return
        }

        val opStrs = getOpStrs(insn, block)
        val targetAddr = calcTargetAddr(opStrs[0], block, insn)
        val map = LinkedHashMap<Parameter, Any?>()

        val call = CallInsn(
            insn.address,
            targetAddr,
            map,
            block.method.retSequence++
        )
        block.method.addRetValue(call.retValue)

        block.removeLastInsn()
        block.addInsn(call)

        val result = block.lookupMethodInfoAndApplyResult(call)

        if (result) {
            if (call.retValue.type.lowercase() == "double" || call.retValue.type.lowercase() == "float") {
                val variable = block.createVariable(block.parseOperand("d0"))
                block.setVariableValue(variable, call.retValue)
                // 同步更新 containerValues，确保后续指令读取 d0 时获得返回值
                block.setContainerValue(Register("d0", block), call.retValue)
                val retAssign = AssignInsn(
                    call.addr + 1,
                    variable,
                    call.retValue,
                    false,
                    null
                )
                retAssign.retAssign = true
                block.addInsn(retAssign, false)
            } else if (call.retValue.type.lowercase() != "void") {
                val variable = block.createVariable(block.parseOperand(this.retRegister))
                block.setVariableValue(variable, call.retValue)
                // 同步更新 containerValues，确保后续指令读取 x0/w0 时获得返回值
                block.setContainerValue(Register(this.retRegister, block), call.retValue)
                val retAssign = AssignInsn(
                    call.addr + 1,
                    variable,
                    call.retValue,
                    false,
                    null
                )
                retAssign.retAssign = true
                block.addInsn(retAssign, false)
            }
        } else {
            // 未知方法: 同时赋值给 x0 和 d0
            var variable = block.createVariable(block.parseOperand(this.retRegister))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValue(Register(this.retRegister, block), call.retValue)
            val retAssign1 = AssignInsn(
                call.addr + 1,
                variable,
                call.retValue,
                false,
                null
            )
            retAssign1.retAssign = true
            block.addInsn(retAssign1, false)

            variable = block.createVariable(block.parseOperand("d0"))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValue(Register("d0", block), call.retValue)
            val retAssign2 = AssignInsn(
                call.addr + 2,
                variable,
                call.retValue,
                false,
                null
            )
            retAssign2.retAssign = true
            block.addInsn(retAssign2, false)
        }
    }

    // blr xN → indirect call
    private fun handle_blr(block: Block, insn: CsInsn) {
        if (!options.parseMethodInvoke) {
            return
        }

        val opStrs = getOpStrs(insn, block)
        // 尝试从寄存器值中获取目标地址
        val regValue = DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, insn).value
        val targetAddr = if (NumberUtils.isValidLong(regValue)) {
            NumberUtils.toLong(regValue!!)
        } else {
            -1L
        }

        val map = LinkedHashMap<Parameter, Any?>()
        val call = CallInsn(
            insn.address,
            targetAddr,
            map,
            block.method.retSequence++
        )
        block.method.addRetValue(call.retValue)

        block.removeLastInsn()
        block.addInsn(call)

        // 间接调用也需要参数分析（目标地址已知时尝试 SVM 查找 + callee 分析）
        val result = if (targetAddr > 0) {
            block.lookupMethodInfoAndApplyResult(call)
        } else {
            block.analyzeCalleeAndApplyParams(call)
        }

        if (result) {
            if (call.retValue.type.lowercase() == "double" || call.retValue.type.lowercase() == "float") {
                val variable = block.createVariable(block.parseOperand("d0"))
                block.setVariableValue(variable, call.retValue)
                block.setContainerValue(Register("d0", block), call.retValue)
                val retAssign = AssignInsn(call.addr + 1, variable, call.retValue, false, null)
                retAssign.retAssign = true
                block.addInsn(retAssign, false)
            } else if (call.retValue.type.lowercase() != "void") {
                val variable = block.createVariable(block.parseOperand(this.retRegister))
                block.setVariableValue(variable, call.retValue)
                block.setContainerValue(Register(this.retRegister, block), call.retValue)
                val retAssign = AssignInsn(call.addr + 1, variable, call.retValue, false, null)
                retAssign.retAssign = true
                block.addInsn(retAssign, false)
            }
        } else {
            // 未知方法: 同时赋值给 x0 和 d0
            var variable = block.createVariable(block.parseOperand(this.retRegister))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValue(Register(this.retRegister, block), call.retValue)
            val retAssign1 = AssignInsn(call.addr + 1, variable, call.retValue, false, null)
            retAssign1.retAssign = true
            block.addInsn(retAssign1, false)

            variable = block.createVariable(block.parseOperand("d0"))
            block.setVariableValue(variable, call.retValue)
            block.setContainerValue(Register("d0", block), call.retValue)
            val retAssign2 = AssignInsn(call.addr + 2, variable, call.retValue, false, null)
            retAssign2.retAssign = true
            block.addInsn(retAssign2, false)
        }
    }

    // ===== 比较指令 =====

    // cmp x0, x1 / cmp x0, #0x10
    // tst x0, x1 (等价于 ands xzr, x0, x1)
    private fun handle_cmp(block: Block, insn: CsInsn) {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) return

        val value0 = DynamicAsmOpExpression(opStrs[0], block, Location.SOURCE, insn).value
        val value1 = DynamicAsmOpExpression(opStrs[1], block, Location.SOURCE, insn).value

        block.removeLastInsn()
        block.addInsn(
            CmpInsn(
                insn.address,
                insn.mnemonic,
                value0,
                value1,
                value0,
                value1,
                insn
            )
        )
    }

    // ===== 分支指令 =====

    // b #0x12345 → unconditional branch
    private fun handle_branch(block: Block, insn: CsInsn): Long {
        val opStrs = getOpStrs(insn, block)
        val targetAddr = calcTargetAddr(opStrs[0], block, insn)
        block.removeLastInsn()
        block.addInsn(JmpInsn(insn.address, targetAddr))
        return targetAddr
    }

    // b.eq, b.ne, etc. → conditional branch (needs preceding cmp/tst)
    private fun handle_bcc(block: Block, insn: CsInsn, index: Int): Long {

        val prevInstruction = block.method.getAsmInsnByIndex(index - 1)
        if (prevInstruction == null) {
            block.removeLastInsn()
            return -1
        }

        if (prevInstruction.mnemonic != "cmp" && prevInstruction.mnemonic != "tst"
            && prevInstruction.mnemonic != "cmn" && prevInstruction.mnemonic != "subs"
            && prevInstruction.mnemonic != "ands"
        ) {
            block.removeLastInsn()
            return -1
        }

        if (block.previousInsn() !is CmpInsn) {
            block.removeLastInsn()
            return -1
        }

        val cmpInsn = block.previousInsn() as CmpInsn

        val opStrs = getOpStrs(insn, block)
        val targetAddr = calcTargetAddr(opStrs[0], block, insn)

        block.removeLastInsn()
        val jccInsn = JccInsn(insn.address, insn.mnemonic, targetAddr)
        block.addInsn(jccInsn)

        bccToIf(block, jccInsn, cmpInsn)

        return targetAddr
    }

    // cbz x0, #target → if (x0 == 0) goto target
    // cbnz x0, #target → if (x0 != 0) goto target
    private fun handle_cbz_cbnz(block: Block, insn: CsInsn, symbol: String): Long {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 2) {
            block.removeLastInsn()
            return -1
        }

        val reg = opStrs[0]
        val targetAddrStr = opStrs[1]
        val targetAddr = calcTargetAddr(targetAddrStr, block, insn)

        val regValue = DynamicAsmOpExpression(reg, block, Location.SOURCE, insn).value

        // 构造合成的 CmpInsn 和 IfInsn
        val cmpInsn = CmpInsn(insn.address, "cmp", regValue, 0, regValue, 0, insn)

        block.removeLastInsn()

        val ifInsn = IfInsn(
            insn.address,
            regValue,
            0,
            regValue,
            0,
            targetAddr,
            symbol,
            cmpInsn
        )
        block.addInsn(ifInsn)

        return targetAddr
    }

    // tbz x0, #5, #target → if ((x0 >> 5) & 1 == 0) goto target
    // tbnz x0, #5, #target → if ((x0 >> 5) & 1 != 0) goto target
    private fun handle_tbz_tbnz(block: Block, insn: CsInsn, symbol: String): Long {
        val opStrs = getOpStrs(insn, block)
        if (opStrs.size < 3) {
            block.removeLastInsn()
            return -1
        }

        val reg = opStrs[0]
        val bitStr = opStrs[1]
        val targetAddrStr = opStrs[2]
        val targetAddr = calcTargetAddr(targetAddrStr, block, insn)

        val regValue = DynamicAsmOpExpression(reg, block, Location.SOURCE, insn).value
        val bit = NumberUtils.toLong(bitStr)
        val mask = 1L shl bit.toInt()

        val leftExpr = Expression(regValue, "&", mask)
        val cmpInsn = CmpInsn(insn.address, "tst", leftExpr, 0, leftExpr, 0, insn)

        block.removeLastInsn()

        val ifInsn = IfInsn(
            insn.address,
            leftExpr,
            0,
            leftExpr,
            0,
            targetAddr,
            symbol,
            cmpInsn
        )
        block.addInsn(ifInsn)

        return targetAddr
    }

    private fun handle_ret(block: Block, insn: CsInsn) {
        block.removeLastInsn()
        block.addInsn(RetInsn(insn.address, insn.mnemonic, insn.opStr))
    }

    // ===== Block 分割与 CFG 构建 =====

    private fun splitBlocks(currentBlockNode: BlockNode, currentIndex: Int, targetAddr: Long) {
        val targetIndex = method.getIndexOfAsmInsn(targetAddr)
        enterNewBlock(currentBlockNode, currentIndex + 1)
        enterNewBlock(currentBlockNode, targetIndex)
    }

    private fun enterNewBlock(parent: BlockNode, subIndex: Int) {
        if (subIndex < 0 || subIndex >= method.getAsmInsnsSize()) {
            return
        }

        val addr = method.getAsmInsnByIndex(subIndex)!!.address
        val sub = method.getBlockNode(addr) ?: BlockNode(Block(method, addr))
        sub.value.setVariableValues(parent.value)
        sub.value.setContainerValues(parent.value)

        method.putEdge(parent, sub)
        createCFG(sub, subIndex)
    }

    // ===== 堆对象赋值辅助 =====

    private fun handleHeapObjectAssign(target: String, addr: Long, block: Block, insn: CsInsn) {
        val operand = block.parseOperand(target)
        val variable = block.createVariable(operand)

        val heapDataInfo = block.method.binaryFile.getInstanceFromHeap(addr)
        if (heapDataInfo != null) {
            block.setVariableValue(variable, heapDataInfo.value)
        } else {
            block.setVariableValue(variable, addr.toString())
        }
        block.removeLastInsn()

        block.addInsn(
            AssignInsn(
                insn.address,
                variable, block.getVariableImmValue(variable, false), false, insn
            )
        )
    }

    // ===== 操作数解析辅助 =====

    /**
     * 智能分割 ARM64 操作数字符串
     * 需要正确处理方括号内的逗号，例如 [x0, #0x10]
     */
    private fun getOpStrs(insn: CsInsn, block: Block): List<String> {
        val result = mutableListOf<String>()
        var current = StringBuilder()
        var bracketDepth = 0

        for (c in insn.opStr) {
            if (c == '[') bracketDepth++
            else if (c == ']') bracketDepth--

            if (c == ',' && bracketDepth == 0) {
                result.add(current.toString().trim())
                current = StringBuilder()
            } else {
                current.append(c)
            }
        }

        if (current.isNotEmpty()) {
            result.add(current.toString().trim())
        }

        // 合并移位修饰符: 只对寄存器操作数合并 (例如 ["x2", "lsl #3"] → ["x2 lsl #3"])
        // 不对立即数操作数合并 (例如 ["#0x4", "lsl #16"] 保持不变，由 handle_movz/movk 处理)
        val shiftPrefixes = listOf("lsl", "lsr", "asr", "ror", "sxtw", "sxth", "sxtb", "uxtw", "uxth", "uxtb")
        val merged = mutableListOf<String>()
        for (part in result) {
            val trimmed = part.trim()
            if (merged.isNotEmpty() && shiftPrefixes.any { trimmed.startsWith(it) }) {
                val prev = merged.last()
                // 只有前一个操作数是寄存器时才合并（不以 # 和数字开头）
                val isRegister = prev.matches(Regex("^[a-zA-Z].*"))
                        && !prev.startsWith("#") && !prev.startsWith("0x") && !prev.all { it.isDigit() }
                if (isRegister) {
                    merged[merged.size - 1] = prev + " " + trimmed
                } else {
                    merged.add(trimmed)
                }
            } else {
                merged.add(trimmed)
            }
        }

        return merged.map { normalizeOperand(it) }
    }

    /**
     * 将 ARM64 操作数格式标准化为与 DynamicAsmOpExpression 兼容的格式：
     * - 去除 # 前缀
     * - 将 [xN, #offset] 转换为 [xN+offset]
     * - 处理 pre/post-indexed 寻址: [xN, #offset]! / [xN], #offset
     */
    private fun normalizeOperand(op: String): String {
        var result = op.trim()

        // 处理 post-indexed: 不需要特殊处理偏移部分（已在方括号外）

        // 去除 # 前缀（立即数标识）
        if (result.startsWith("#")) {
            result = result.removePrefix("#")
        }

        // 处理方括号内的寻址模式
        if (result.startsWith("[") && (result.endsWith("]") || result.endsWith("]!"))) {
            val preidx = result.endsWith("]!")
            result = if (preidx) result.removeSuffix("!") else result

            val inner = result.removePrefix("[").removeSuffix("]")

            // 将 xN, #offset 转换为 xN+offset
            val parts = inner.split(",").map { it.trim() }
            if (parts.size == 2) {
                var offset = parts[1].removePrefix("#").trim()
                // 如果偏移是负数，用减号
                if (offset.startsWith("-")) {
                    result = "[${parts[0]}${offset}]"
                } else {
                    result = "[${parts[0]}+${offset}]"
                }
            } else {
                result = "[${inner.trim()}]"
            }
        }

        return result
    }

    private fun getOperands(insn: CsInsn, block: Block): List<Operand> {
        val operands = ArrayList<Operand>()
        val opStrs = getOpStrs(insn, block)

        for (opStr in opStrs) {
            val operand = block.parseOperand(opStr)
            operands.add(operand)
        }

        return operands
    }

    // ===== 路径分析与数据流 =====

    private fun extractRegisterAssigns() {
        traverse(null, method.root) { inputNode, blockNode ->
            blockNode.value.extractRegisterAssigns(inputNode)
        }
    }

    private fun eliminateRedundantAssigns() {
        for (route in method.routes) {
            eliminateRedundantAssigns(route)
        }

        for (node in nodes) {
            val block = node.value
            // 循环体内的寄存器赋值不参与消除，因为它们在下一次迭代中会被使用
            if (block.inLoop) continue
            for (insn in block.insns) {
                if (insn !is AssignInsn) {
                    continue
                }
                insn.removable = checkRemovable(insn)
            }
        }
    }

    private fun eliminateRedundantAssigns(route: Route) {
        var initSet = HashSet<String>()
        for (node in route.path.reversed()) {
            initSet = node.value.eliminateRedundantAssigns(initSet, route)
        }
    }

    /** 判据同 amd64：路径覆盖到就按路径的交集判；没覆盖到时只有寄存器赋值才可能删。 */
    private fun checkRemovable(insn: AssignInsn): Boolean {
        var removable = true
        var hasEntry = false
        for (route in method.routes) {
            if (route.removeMap.contains(insn.addr)) {
                hasEntry = true
                removable = removable and route.removeMap[insn.addr]!!
            }
        }
        if (hasEntry) return removable
        return dataRegisters.contains(insn.variable.toString())
    }

    private fun createRoute() {
        goThrough(method.root) { blockNode, path ->
            if (blockNode.value.terminal) {
                method.routes.add(Route(path))
            }

            var inputNode: BlockNode? = null
            if (path.size >= 2) {
                inputNode = path[path.size - 2]
            }
            analyzeAndAddVarMap(inputNode, blockNode)
        }
    }

    private fun goThrough(startNode: BlockNode, func: (BlockNode, ArrayList<BlockNode>) -> Unit) {
        goThrough(startNode, ArrayList<BlockNode>(), null, func)
    }

    private fun goThrough(
        currentNode: BlockNode,
        path: ArrayList<BlockNode>,
        targetNode: BlockNode?,
        func: (BlockNode, ArrayList<BlockNode>) -> Unit
    ) {
        path.add(currentNode)
        func.invoke(currentNode, path)

        when (currentNode) {
            is IfBlockNode -> {
                if (currentNode.type == IfBlockNode.Type.IF) {
                    goThrough(
                        currentNode.header,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode() ?: targetNode,
                        func
                    )
                }

                if (currentNode.type == IfBlockNode.Type.IF || currentNode.type == IfBlockNode.Type.IF_THEN_ELSE) {
                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getThenNode()!!,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode() ?: targetNode,
                        func
                    )
                }

                if (currentNode.type == IfBlockNode.Type.IF_THEN_ELSE || currentNode.type == IfBlockNode.Type.IF_GOTO_ELSE) {
                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getElseNode()!!,
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode() ?: targetNode,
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
                        func
                    )

                    path.add(currentNode.header)
                    goThrough(
                        currentNode.getLoopNode(),
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode(),
                        func
                    )
                } else if (currentNode.type == WhileBlockNode.Type.DO_WHILE || currentNode.type == WhileBlockNode.Type.WHILE_TRUE) {
                    goThrough(
                        currentNode.getLoopNode(),
                        path.clone() as ArrayList<BlockNode>,
                        currentNode.getFollowNode(),
                        func
                    )
                }
            }

            is LatchBlockNode -> {
                val whileIndex = path.lastIndexOf(currentNode.whileNode)
                var currentIndex = path.lastIndexOf(currentNode)
                if (whileIndex < 0 || currentIndex < 0) {
                    // whileNode 不在路径中 (可能被嵌套循环处理跳过), 直接返回
                    return
                }
                val route = Route(path.subList(whileIndex, currentIndex + 1))
                if (this.latchRoutes[route] == null) {
                    this.latchRoutes[route] = 1
                } else {
                    if (this.latchRoutes[route]!! >= 2) {
                        return
                    }
                    this.latchRoutes[route] = 2
                }
                goThrough(currentNode.whileNode, path.clone() as ArrayList<BlockNode>, null, func)
                return
            }

            is ContinueBlockNode -> {
                val whileIndex = path.lastIndexOf(currentNode.whileNode)
                var currentIndex = path.lastIndexOf(currentNode)
                if (whileIndex < 0 || currentIndex < 0) {
                    // whileNode 不在路径中 (可能被嵌套循环处理跳过), 直接返回
                    return
                }
                val route = Route(path.subList(whileIndex, currentIndex + 1))
                if (this.continueRoutes[route] == null) {
                    this.continueRoutes[route] = 1
                } else {
                    if (this.continueRoutes[route]!! >= 2) {
                        return
                    }
                    this.continueRoutes[route] = 2
                }
                goThrough(currentNode.whileNode, path.clone() as ArrayList<BlockNode>, null, func)
                return
            }

            is BreakBlockNode -> {
                val whileNode = currentNode.whileNode
                whileNode.getFollowNode()?.let {
                    goThrough(it, path.clone() as ArrayList<BlockNode>, null, func)
                }
                return
            }

            is BlockNode -> {
                if (currentNode.value.terminal) {
                    return
                }

                if (method.successors(currentNode).isEmpty()) {
                    targetNode?.let { goThrough(targetNode, path.clone() as ArrayList<BlockNode>, null, func) }
                } else {
                    for (child in method.successors(currentNode)) {
                        val updatedChild = child.getUpdatedNode()
                        // 防止未被结构化（LatchBlockNode/ContinueBlockNode）捕获的回边导致无限递归
                        if (path.contains(updatedChild)) continue
                        goThrough(updatedChild, path.clone() as ArrayList<BlockNode>, targetNode, func)
                    }
                }
            }
        }
    }

    private fun analyzeAndAddVarMap(inputNode: BlockNode?, currentNode: BlockNode) {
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

    private fun traverse(inputNode: BlockNode?, currentNode: BlockNode, func: (BlockNode?, BlockNode) -> Unit) {
        traverse(inputNode, currentNode, func, HashSet())
    }

    private fun traverse(inputNode: BlockNode?, currentNode: BlockNode, func: (BlockNode?, BlockNode) -> Unit, visited: MutableSet<Long>) {
        // 防止CFG中的环路导致无限递归
        if (!visited.add(currentNode.value.addr)) return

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

    private fun applyAssign(container: Any?, value: Any?, block: Block, insn: CsInsn) {
        if (container is Container) {
            block.setContainerValue(container, value)
            block.removeLastInsn()
            block.addInsn(
                AssignInsn(
                    insn.address,
                    container,
                    value, false, insn
                )
            )
        } else if (container is InstanceInfo) {
            // ARM64 str 到实例字段: str value, [instance+offset]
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
            throw AnalyzerException("Can't parse target to a container: ${InsnUtils.insnToStr(insn)}")
        }
    }

    private fun calcTargetAddr(opStr: String, block: Block, insn: CsInsn): Long {
        val value = DynamicAsmOpExpression(opStr, block, Location.SOURCE, insn).value
        if (!NumberUtils.isValidLong(value)) {
            Logger.ERROR("Invalid target addr: ${InsnUtils.insnToStr(insn)}")
            return -1L
        }
        return NumberUtils.toLong(value!!)
    }
}
