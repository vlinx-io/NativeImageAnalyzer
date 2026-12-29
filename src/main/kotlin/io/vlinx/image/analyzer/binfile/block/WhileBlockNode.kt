package io.vlinx.image.analyzer.binfile.block

import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir0.insn.BreakInsn
import io.vlinx.image.analyzer.ir0.insn.ContinueInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.util.ConditionUtils
import io.vlinx.image.analyzer.util.DataUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-12-31
 * @version 1.0.0
 */


class WhileBlockNode(val method: Method, var header: BlockNode) :
    BlockNode(header.value) {

    // 回边节点，也就是重新循环回header的节点
    lateinit var latch: BlockNode

    // 循环体开始节点
    private lateinit var loop: BlockNode

    // 当两个分支都循环回 header 时, altLoop 记录另一个分支 (条件跳转目标)
    var altLoop: BlockNode? = null

    // 标记两个分支是否都循环回 header (while(true) + inner if-else)
    var bothBranchesLoop = false

    // 循环外节点（真正的死循环时为null）
    var follow: BlockNode? = null

    lateinit var type: Type

    enum class Type(val s: String) {
        WHILE("while"),
        DO_WHILE("do-while"),

        // 无限循环
        WHILE_TRUE("while-true"),
    }

    init {
        nodeInit()
    }

    private fun nodeInit() {
        // 如果仅有一个循环路径
        if (header.loopRoutes.keys.size == 1) {
            this.latch = header.loopRoutes.keys.elementAt(0)
        } else {
            // 如果有多个循环路径，说明有多个回边节点
            // 如果有多个回边节点，必然一个是latch节点，其他是continue节点
            // 包含latch节点的路径必然会包含continue节点，而continue节点的路径不包含latch节点
            // 所以可以计算两个路径的差异，在差异路径中的节点就是latch节点

            val route1 = header.loopRoutes.values.elementAt(0)
            val route2 = header.loopRoutes.values.elementAt(1)

            val diff = DataUtils.diff(route1.toSet(), route2.toSet())
            this.latch = header.loopRoutes.keys.filter { diff.contains(it) }[0]
        }

        // 因为后面只需要判断出loop节点与follow节点，所以任意取一条路径就可以了，第一条路径肯定存在，所以取第一条路径
        val route = header.loopRoutes.values.elementAt(0)

        val multipleConditionalTails = header.loopRoutes.keys.size > 1 && header.loopRoutes.keys.all { it.value.lastInsn() is IfInsn }
        var keepBackEdges = multipleConditionalTails
        if (multipleConditionalTails) {
            // Distinct conditional back edges have distinct tests and tail work;
            // no single one can stand for the condition of a Java do-while.
            method.multiTailLoopBlocks.add(header.value.addr)
            header.loopRoutes.values.flatten().forEach { method.multiTailLoopBlocks.add(it.value.addr) }

            this.type = Type.WHILE_TRUE
            this.loop = this.header
            this.follow = null
        } else if (header.value.firstInsn() is IfInsn) {
            this.type = Type.WHILE
            val ifInsn = this.header.value.firstInsn() as IfInsn

            // 直接根据IfInsn的target匹配后继节点，避免condSuccessor因lastInsn!=firstInsn返回null
            val successors = method.successors(this.header)
            var cond: BlockNode? = null
            var direct: BlockNode? = null
            for (s in successors) {
                if (s.value.addr == ifInsn.target || ifInsn.target + Constants.LOOP_ADDR_PREFIX == s.value.addr) {
                    cond = s
                } else {
                    direct = s
                }
            }

            if (cond == null || direct == null) {
                // 循环头只有1个后继 — CFG优化移除了另一个分支
                // 利用loop route信息判断现有后继是循环体还是退出
                val allRoutes = header.loopRoutes.values
                val routeNodeSet = allRoutes.flatMap { it }.toSet()

                if (cond != null && direct == null) {
                    // 已有cond (匹配ifInsn.target)，缺少direct (退出/follow)
                    // cond在route中 → cond是循环体入口，缺失的direct是follow
                    if (routeNodeSet.contains(cond)) {
                        this.loop = cond
                        // 查找follow: route中最大地址之后的第一个block
                        this.follow = findFollowAfterRoute(routeNodeSet)
                            ?: return
                    } else {
                        // cond不在route中 → cond是exit，缺失的direct是loop body
                        // 这种情况不太可能发生 (因为route一定包含从header可达的循环体节点)
                        return
                    }
                } else if (direct != null && cond == null) {
                    // 已有direct (不匹配ifInsn.target)，缺少cond (ifInsn.target)
                    // direct在route中 → direct是循环体(fallthrough进入)，缺失的cond是exit/follow
                    if (routeNodeSet.contains(direct)) {
                        this.loop = direct
                        this.follow = findFollowAfterRoute(routeNodeSet)
                            ?: return
                        // direct是循环体但原始条件跳转到exit，翻转条件使条件变为"进入循环"
                        ifInsn.symbol = ConditionUtils.oppositeSymbol(ifInsn.symbol)
                        ifInsn.target = direct.value.addr
                    } else {
                        // direct不在route中 → direct是exit/follow，缺失的cond是loop body
                        // loop body是route中header的后继
                        val routeBodyEntry = routeNodeSet.firstOrNull { it != header && it.value.addr != header.value.addr }
                        if (routeBodyEntry != null) {
                            this.loop = routeBodyEntry
                            this.follow = direct
                        } else {
                            return
                        }
                    }
                } else {
                    // 两个都是null，无法处理
                    return
                }

                val whileInsn = ifInsn.toWhileInsn()
                header.value.insns.set(0, whileInsn)
            } else {
                // 检查是否两个分支都在循环路径中 (都循环回到 header)
                // 直接包含在路径中, 或其后继节点包含在路径中 (即分支合并进循环体)
                val allRoutes = header.loopRoutes.values
                val routeNodeSet = allRoutes.flatMap { it }.toSet()
                val condInLoop = routeNodeSet.contains(cond) ||
                        method.successors(cond).any { routeNodeSet.contains(it) }
                val directInLoop = routeNodeSet.contains(direct) ||
                        method.successors(direct).any { routeNodeSet.contains(it) }

                val nativeFollow = if (condInLoop && directInLoop) {
                    io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)?.let { native ->
                        io.vlinx.image.analyzer.ir1.analysis.NativeNaturalLoop.prove(native, header.value.addr)
                            ?.normalExits?.singleOrNull()
                    }?.let { method.getBlockNode(it) }
                } else null
                if (nativeFollow != null) {
                    // Neither arm exits the loop. Keep the native branch and
                    // conditional back edges; explicit breaks target the proved exit.
                    this.type = Type.WHILE_TRUE
                    this.loop = this.header
                    this.follow = nativeFollow
                    keepBackEdges = true
                    method.multiTailLoopBlocks.add(header.value.addr)
                    header.loopRoutes.values.flatten().forEach { method.multiTailLoopBlocks.add(it.value.addr) }
                } else if (condInLoop && directInLoop) {
                    // 两个分支都循环回 header → while(true) with inner if-else
                    // 保持 WHILE 分类, 让图结构化正常进行, 由 code generator 输出 while(true)
                    this.bothBranchesLoop = true
                    this.altLoop = cond

                    // 选 direct (fallthrough) 作为主循环体
                    this.follow = cond  // cond 作为 "follow" 让图结构化处理
                    this.loop = direct
                    ifInsn.symbol = ConditionUtils.oppositeSymbol(ifInsn.symbol)
                    ifInsn.target = direct.value.addr

                    val whileInsn = ifInsn.toWhileInsn()
                    header.value.insns.set(0, whileInsn)
                } else {
                    // 真分支进入循环
                    if (route.contains(cond)) {
                        this.follow = direct
                        this.loop = cond
                    }
                    // 假分支进入循环
                    else {
                        this.follow = cond
                        this.loop = direct
                        //翻转if语句，转换为真分支进入循环
                        ifInsn.symbol = ConditionUtils.oppositeSymbol(ifInsn.symbol)
                        ifInsn.target = direct.value.addr
                    }

                    val whileInsn = ifInsn.toWhileInsn()
                    // if语句换为while语句
                    header.value.insns.set(0, whileInsn)
                }
            }

        } else if (latch.value.lastInsn() is IfInsn) {
            this.type = Type.DO_WHILE
            val ifInsn = this.latch.value.lastInsn() as IfInsn

            // 直接根据IfInsn的target匹配后继节点
            val successors = method.successors(this.latch)
            var cond: BlockNode? = null
            var direct: BlockNode? = null
            for (s in successors) {
                if (s.value.addr == ifInsn.target || ifInsn.target + Constants.LOOP_ADDR_PREFIX == s.value.addr) {
                    cond = s
                } else {
                    direct = s
                }
            }

            if (cond == null || direct == null) return

            // 真分支进入循环
            if (cond.value.addr == this.header.value.addr) {
                this.follow = direct
                this.loop = cond
            } else {
                this.follow = cond
                this.loop = direct
                // 翻转if
                ifInsn.symbol = ConditionUtils.oppositeSymbol(ifInsn.symbol)
                ifInsn.target = direct.value.addr
            }

            val whileInsn = ifInsn.toWhileInsn()
            whileInsn.removable = true
            latch.value.insns.removeLastOrNull()
            latch.value.insns.add(whileInsn)

        } else {
            this.type = Type.WHILE_TRUE
            this.loop = this.header
            val routeSet = LinkedHashSet<BlockNode>()
            this.header.loopRoutes.values.forEach { routeSet.addAll(it) }

            // 遍历寻找follow节点，使用routeSet排除所有循环路径中的节点
            val dfs = method.depthFirstPreOrder(this.header)
            var followNode: BlockNode? = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)?.let { native ->
                io.vlinx.image.analyzer.ir1.analysis.NativeNaturalLoop.prove(native, header.value.addr)
                    ?.normalExits?.singleOrNull()
            }?.let { method.getBlockNode(it) }
            if (followNode != null) {
                // The latch is unconditional here; its final jump is implicit in while(true).
                method.multiTailLoopBlocks.add(header.value.addr)
                header.loopRoutes.values.flatten().forEach { method.multiTailLoopBlocks.add(it.value.addr) }
            }
            for (node in if (followNode == null) dfs else emptyList()) {
                if (!routeSet.contains(node)) {
                    followNode = node
                    break
                }
            }

            // 回退策略1: 查找循环路径节点的后继中不在路径内的节点
            if (followNode == null) {
                for (node in routeSet) {
                    for (succ in method.successors(node)) {
                        if (!routeSet.contains(succ)) {
                            followNode = succ
                            break
                        }
                    }
                    if (followNode != null) break
                }
            }

            // 回退策略2: 按地址顺序查找循环之后的第一个块（必须有实际的边从循环内连出）
            if (followNode == null) {
                val maxAddr = routeSet.maxOfOrNull { it.value.addr } ?: this.header.value.addr
                followNode = method.getBlockNodes(true)
                    .firstOrNull { it.value.addr > maxAddr && !routeSet.contains(it)
                            && method.predecessors(it).any { pred -> routeSet.contains(pred) } }
            }

            // 如果实在找不到follow节点（真正的死循环），follow保持为null
            if (followNode != null) {
                this.follow = method.getBlockNode(followNode.value.addr) ?: followNode
            }

        }


        // 不能把loop代码中跟follow的连接切掉了，切掉了就无法还原出break代码
        val followNode2 = this.follow
        if (followNode2 != null) {
            if (this.header.value.addr != this.loop.value.addr) {
                method.removeEdge(this.header, followNode2)
            }
            if (!keepBackEdges) method.removeEdge(this.latch, followNode2)
        }
        if (!keepBackEdges) method.removeEdge(this.latch, this.header)

        // 转换出continue与break语句，由于上面已经把对外的连接都切断了，所以找出来的一定是内部的continue与break语句
        findContinueAndBreak()

        val successors = LinkedHashSet<BlockNode>()
        successors.addAll(method.successors(this.header))
        // header与后面的连接可以保留也可以切断，为了便于路径分析切断header与后面的连接
        if (this.type == Type.WHILE) {
            successors.forEach {
                method.removeEdge(this.header, it)
            }
        } else {
            // TODO 这段代码其实没有必要了，在前面findContinueAndBreak中应该切除连接了
            val followAddr = this.follow?.value?.addr
            if (followAddr != null) {
                successors.forEach {
                    if (it.value.addr == followAddr) {
                        method.removeEdge(this.header, it)
                    }
                }
            }
        }

        val pres = LinkedHashSet<BlockNode>()
        pres.addAll(method.predecessors(this.header))
        pres.forEach {
            method.removeEdge(it, this.header)
            method.putEdge(it, this)
        }


        this.follow?.let { method.putEdge(this, it) }
        method.addBlockNode(this.header.value.addr, this)

        val newLatch = LatchBlockNode(this.latch.value, this)
        method.replaceNode(this.latch, newLatch)
        this.latch = newLatch

        if (this.header.value.addr == this.latch.value.addr) {
            this.header = this.latch
        }

        if (this.loop.value.addr == this.latch.value.addr) {
            this.loop = this.latch
        }


    }

    fun desc(): String {
        val builder = StringBuilder()

        builder.append("Type: $type\n")
        builder.append("Header: ${header.value.blockName()}\n")
        builder.append("Follow: ${follow?.value?.blockName() ?: "<none>"}\n")

        return builder.toString()
    }

    private fun findContinueAndBreak() {
        findContinueAndBreak(null, this.loop, HashSet())
    }

    // 遍历，如果遇到header节点则转换成一条continue语句，如果遇到follow节点，则转换为一条break语句
    private fun findContinueAndBreak(inputNode: BlockNode?, currentNode: BlockNode, visited: MutableSet<Long>) {
        // 防止循环体内的环路导致无限递归


        if (inputNode != null) {
            when (currentNode.value.addr) {
                // 走到了头结节说明是continue语句
                this.header.value.addr -> {
                    if (this.type == Type.WHILE || this.type == Type.WHILE_TRUE) {
                        val continueBlock = Block(method, currentNode.value.addr + Constants.LOOP_ADDR_PREFIX)
                        continueBlock.addInsn(ContinueInsn(currentNode.value.addr), false)
                        method.removeEdge(inputNode, currentNode)
                        val continueNode = ContinueBlockNode(continueBlock, this)
                        method.putEdge(inputNode, continueNode)
                        method.addBlockNode(continueBlock.addr, continueNode)
                        return
                    }

                }

                // 走到尾节点，也是continue语句
                this.latch.value.addr -> {
                    if (this.type == Type.DO_WHILE && inputNode.value.lastInsn() is IfInsn && !inputNode.value.lastInsn()!!.removable) {
                        val continueBlock = Block(method, currentNode.value.addr + Constants.LOOP_ADDR_PREFIX)
                        continueBlock.addInsn(ContinueInsn(currentNode.value.addr), false)
                        method.removeEdge(inputNode, currentNode)
                        val continueNode = ContinueBlockNode(continueBlock, this)
                        method.putEdge(inputNode, continueNode)
                        method.addBlockNode(continueBlock.addr, continueNode)
                        return
                    }

                }

                // 走到循环外节点，说明是break语句
                this.follow?.value?.addr -> {
                    val breakBlock = Block(method, currentNode.value.addr + Constants.LOOP_ADDR_PREFIX)
                    breakBlock.addInsn(BreakInsn(currentNode.value.addr), false)
                    method.removeEdge(inputNode, currentNode)
                    val breakNode = BreakBlockNode(breakBlock, this)
                    method.putEdge(inputNode, breakNode)
                    method.addBlockNode(breakBlock.addr, breakNode)
                    return
                }


            }
        }

        if (!visited.add(currentNode.value.addr)) return
        val set = LinkedHashSet<BlockNode>()
        set.addAll(method.successors(currentNode))

        set.forEach {
            findContinueAndBreak(currentNode, it, visited)
        }

    }

    override fun toString(): String {
        return "${type}_0x${header.value.addr.toString(16)}"
    }

    /**
     * 在循环路由节点之后查找 follow 节点。
     *
     * 核心问题: optimizeBlocks 可能移除了循环出口附近的空块和死端块，
     * 导致循环后续的代码路径断裂。需要找到一个在 CFG 中实际可用的 follow。
     *
     * 策略:
     * 1. 按地址排序查找循环路径最大地址之后、有 outgoing edges 的第一个 CFG 节点
     * 2. 从 route 节点的后继中查找不在 route 内的、有 outgoing edges 的节点
     * 3. 放宽约束: 使用 blockNodes 中任何 addr > maxAddr 且有 outgoing edges 的节点
     * 4. 终极回退: 接受没有 outgoing edges 的节点 (可能是 return block 或真正的终点)
     */
    private fun findFollowAfterRoute(routeNodeSet: Set<BlockNode>): BlockNode? {
        val maxAddr = routeNodeSet.maxOfOrNull { it.value.addr } ?: return null
        val cfgNodes = method.getCFGNodes()

        // 策略1: 按地址顺序查找路径最大地址之后、在 CFG 且有 outgoing edges、且不能回到header的 block
        val sortedCfgNodes = method.getBlockNodes(true)
            .filter { it.value.addr > maxAddr && !routeNodeSet.contains(it) && cfgNodes.contains(it) }
        for (candidate in sortedCfgNodes) {
            if (method.successors(candidate).isNotEmpty() && !canReachNode(candidate, this.header)) {
                return candidate
            }
        }

        // 策略2: 从循环路径节点的后继中查找不在路径内、且有 outgoing edges、且不能回到header的节点
        for (node in routeNodeSet) {
            if (cfgNodes.contains(node)) {
                for (succ in method.successors(node)) {
                    if (!routeNodeSet.contains(succ) && method.successors(succ).isNotEmpty()
                        && !canReachNode(succ, this.header)) {
                        return succ
                    }
                }
            }
        }

        // 策略3: 放宽限制 — 不在路径内且有 outgoing edges 的第一个 block (即使能回到 header)
        for (candidate in sortedCfgNodes) {
            if (method.successors(candidate).isNotEmpty()) {
                return candidate
            }
        }

        // 策略4: 回退到第一个 addr > maxAddr 的 CFG 节点 (即使是死端)
        return sortedCfgNodes.firstOrNull()
            ?: method.getBlockNodes(true)
                .firstOrNull { it.value.addr > maxAddr && !routeNodeSet.contains(it) }
    }

    /**
     * 检查从 start 出发是否可以通过 CFG 到达 target 节点 (不包括 start == target 的自循环情况)。
     * 用于判断候选 follow 节点是否仍在循环体内。
     */
    private fun canReachNode(start: BlockNode, target: BlockNode): Boolean {
        val visited = HashSet<BlockNode>()
        val stack = ArrayDeque<BlockNode>()
        val cfgNodes = method.getCFGNodes()

        // 从 start 的后继开始 (不把 start 本身当作 target)
        if (cfgNodes.contains(start)) {
            for (succ in method.successors(start)) {
                stack.addLast(succ)
            }
        }
        visited.add(start)

        while (stack.isNotEmpty()) {
            val node = stack.removeLast()
            if (node == target) return true
            if (!visited.add(node)) continue
            if (!cfgNodes.contains(node)) continue
            for (succ in method.successors(node)) {
                if (!visited.contains(succ)) {
                    stack.addLast(succ)
                }
            }
        }
        return false
    }

    fun processIf() {
        val route = ArrayList<BlockNode>()
        val dfs = method.depthFirstPreOrder(this.loop)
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

    fun getLoopNode(): BlockNode {
        // 在while-true(this.loop = this.header)情况下，处理之后，从blockNodes中取出来的就有可能就是本while节点，再以本while节点作为loop节点
        // 进行处理，就会导致死循环，所以这里需要做一个不相等判断
        if (this.loop.getUpdatedNode() != this) {
            this.loop = this.loop.getUpdatedNode()
        }
        return this.loop
    }

    override fun getIR0(brief: Boolean, showRemovable: Boolean, level: Int): String {
        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()
        if (!brief) {
            builder.appendLine("$tab$this:")
        }

        when (type) {
            Type.WHILE -> {
                builder.append("$tab${this.header.value.getIR0(brief, showRemovable)}")
                builder.appendLine("$tab{")
                builder.append(
                    method.getIR0(
                        getLoopNode(),
                        level + 1,
                        brief,
                        showRemovable,
                        HashSet()
                    )
                )
                builder.appendLine("$tab}")
            }

            Type.DO_WHILE -> {
                builder.appendLine("${tab}do\n${tab}{")
                builder.append(
                    method.getIR0(
                        getLoopNode(),
                        level + 1,
                        brief,
                        showRemovable,
                        HashSet()
                    )
                )
                builder.append("$tab}")
                builder.appendLine(this.latch.value.lastInsn()!!.brief())
            }

            Type.WHILE_TRUE -> {
                builder.appendLine("${tab}while(true)\n${tab}{")
                builder.append(
                    method.getIR0(
                        getLoopNode(),
                        level + 1,
                        brief,
                        showRemovable,
                        HashSet()
                    )
                )
                builder.appendLine("$tab}")
            }


        }

        return builder.toString()
    }

    override fun getIR1(level: Int, breif: Boolean): String {
        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()
        when (type) {
            Type.WHILE -> {
                builder.append("$tab${this.header.value.getIR1(breif)}")
                builder.appendLine("$tab{")
                builder.append(
                    method.getIR1(
                        getLoopNode(),
                        level + 1,
                        HashSet(),
                        breif
                    )
                )
                builder.appendLine("$tab}")
            }

            Type.DO_WHILE -> {
                builder.appendLine("${tab}do\n${tab}{")
                builder.append(
                    method.getIR1(
                        getLoopNode(),
                        level + 1,
                        HashSet(),
                        breif
                    )
                )
                builder.append("$tab}")
                // latch节点的最后一条语句在前面的处理将removable设为true，因此可以在这里添加上作为while条件
                val latchStmt = this.latch.value.lastStmt()
                builder.appendLine(latchStmt?.brief() ?: " while(true);")
            }

            Type.WHILE_TRUE -> {
                builder.appendLine("${tab}while(true)\n${tab}{")
                builder.append(
                    method.getIR1(
                        getLoopNode(),
                        level + 1,
                        HashSet(),
                        breif
                    )
                )
                builder.appendLine("$tab}")
            }


        }

        return builder.toString()
    }

    fun getFollowNode(): BlockNode? {
        this.follow?.let { return it.getUpdatedNode() }
        return null
    }

}
