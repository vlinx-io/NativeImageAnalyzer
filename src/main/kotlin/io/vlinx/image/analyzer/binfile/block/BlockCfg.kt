package io.vlinx.image.analyzer.binfile.block

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.insn.RetInsn

/**
 * 块级控制流图。
 *
 * 控制流结构化（[IfBlockNode] / [WhileBlockNode]）会把一部分边从图里摘掉：
 * 分支内部到汇合点的边、latch 回到循环头的边、循环头到 follow 的边，都改成了
 * 结构节点自己的字段。剩下的图不再是完整的控制流，直接拿去做数据流分析会漏路径。
 *
 * 这里把这些边补回来，还原出一张完整的块级图。补法全部照结构节点记录的事实来：
 * then/else/loop 的入口、continue/break 的去向、latch 的回边都在字段里；
 * 只有"分支出口 → 汇合点"这一类没有直接记录，按"区域内没有后继的块"接到该区域的
 * 汇合点上，嵌套时取包含该块的最小区域。
 */
class BlockCfg private constructor(private val method: Method) {

    /** 块起始地址 → 块本身，按发现顺序排列 */
    val blocks = LinkedHashMap<Long, Block>()

    /** 块起始地址 → 该块对应的节点（结构节点与它的 header 共用同一个 Block） */
    val nodes = LinkedHashMap<Long, BlockNode>()

    /**
     * 探到的全部节点，按对象算，不按地址去重。
     *
     * 结构节点会跟内层节点共用同一个块地址 —— `WHILE_TRUE_0x…181` 的循环体就是
     * 一个起始地址同为 0x…181 的 `IfBlockNode`。按地址去重的话内层那个会被当成
     * "已经访问过"跳过，它的 then/else 两支就再也探不到了（intarray 的打印循环体
     * 整个丢掉就是这么来的）。
     */
    private val visitedNodes = LinkedHashSet<BlockNode>()

    val succ = LinkedHashMap<Long, LinkedHashSet<Long>>()
    val pred = LinkedHashMap<Long, LinkedHashSet<Long>>()

    /** 按发现顺序排列的块地址 */
    val order = ArrayList<Long>()

    var rootAddr = 0L
        private set

    companion object {
        fun build(method: Method): BlockCfg {
            val cfg = BlockCfg(method)
            cfg.build()
            return cfg
        }
    }

    /** 从 [fromAddr] 顺着控制流能不能走到 [toAddr]。 */
    fun reaches(fromAddr: Long, toAddr: Long): Boolean {
        if (fromAddr == toAddr) return true
        val seen = HashSet<Long>()
        val stack = ArrayDeque<Long>()
        stack.addLast(fromAddr)
        seen.add(fromAddr)
        while (stack.isNotEmpty()) {
            for (next in succ[stack.removeLast()].orEmpty()) {
                if (next == toAddr) return true
                if (seen.add(next)) stack.addLast(next)
            }
        }
        return false
    }

    /** 这个指令地址落在哪个块里; 找不到返回 null。 */
    fun blockContaining(addr: Long): Long? {
        for ((start, block) in blocks) {
            for (stmt in block.getStmts()) {
                if (stmt.insn.addr == addr) return start
            }
        }
        return null
    }

    /**
     * 从 [entryAddr] 出发、**必须经过它**才能到达的块。
     *
     * 换句话说是被 [entryAddr] 支配的块集合: 从方法入口走到这些块的每一条路径
     * 都会经过 [entryAddr]。求法很直接 —— 把 [entryAddr] 从图上摘掉，
     * 看还有哪些块从方法入口到不了，到不了的就是被它支配的。
     *
     * catch 体的范围正是这个集合: 异常处理代码只有走异常这条路才到得了，
     * 而 try/catch 之后的公共代码正常路径也能到，自然不在里面。
     */
    fun dominatedBy(entryAddr: Long): Set<Long> {
        if (entryAddr !in blocks) return emptySet()

        val reachableWithout = HashSet<Long>()
        val stack = ArrayDeque<Long>()
        if (rootAddr != entryAddr) {
            stack.addLast(rootAddr)
            reachableWithout.add(rootAddr)
        }
        while (stack.isNotEmpty()) {
            val addr = stack.removeLast()
            for (next in succ[addr].orEmpty()) {
                if (next == entryAddr) continue
                if (reachableWithout.add(next)) stack.addLast(next)
            }
        }

        // 被支配的块 = 从 entry 能到达的块里，绕开 entry 就到不了的那些
        val fromEntry = HashSet<Long>()
        stack.addLast(entryAddr)
        fromEntry.add(entryAddr)
        while (stack.isNotEmpty()) {
            val addr = stack.removeLast()
            for (next in succ[addr].orEmpty()) {
                if (fromEntry.add(next)) stack.addLast(next)
            }
        }

        return fromEntry.filterTo(HashSet()) { it !in reachableWithout }
    }

    /**
     * 这个块在图上没有出边，且不是以返回指令结尾。
     *
     * 出现这种块只说明边没补全，不说明执行到这里就停了。数据流分析遇到它时
     * 应当当作"不知道后面会发生什么"，而不是当作程序出口 —— 后者会让整块被判成死代码。
     */
    fun isUnknownExit(addr: Long): Boolean {
        if (succ[addr]?.isNotEmpty() == true) return false
        return nodes[addr]?.value?.lastInsn() !is RetInsn
    }

    /** Structured follows are emission continuations, not necessarily direct
     * loop-header edges. Prune only when all native exits are represented. */
    private fun refineLoopSuccessors() {
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method) ?: return
        for ((start, node) in nodes) {
            if (node !is WhileBlockNode) continue
            val actual = io.vlinx.image.analyzer.ir1.analysis.NativeBlockSuccessors.targets(flow, start, blocks.keys)
                ?: continue
            if (actual.isEmpty()) continue
            val outgoing = succ[start] ?: continue
            fun physical(target: Long): Long {
                val targetNode = nodes[target]
                // Synthetic control transfers contain no value computation.
                return if (target !in flow.instructions && targetNode is BreakBlockNode)
                    succ[target]?.singleOrNull() ?: target else target
            }
            if (!outgoing.map(::physical).containsAll(actual)) continue
            outgoing.removeAll { physical(it) !in actual }
        }
    }

    private val debug = System.getenv("NIA_SPLIT_DEBUG") == "1"

    private fun build() {
        val root = method.root.getUpdatedNode()
        rootAddr = root.value.addr

        val stack = ArrayDeque<BlockNode>()
        stack.addLast(root)
        // catch 代码体只能经异常边到达，从 root 走不到。异常表记着它会被执行，
        // 图里不带上它的话，凡是要问"这条语句在哪个块、能不能到达"的地方
        // 都会认为它不存在。
        for (node in method.isolatedCatchBodyNodes) stack.addLast(node.getUpdatedNode())
        while (stack.isNotEmpty()) {
            val node = stack.removeLast()
            // 按对象去重：同一个地址上可能叠着结构节点和它的内层节点，都要展开
            if (debug) io.vlinx.logging.Logger.INFO("    cfg-walk 0x${node.value.addr.toString(16)} [${node.javaClass.simpleName}] seen=${visitedNodes.contains(node)} succ=" +
                method.successors(node).joinToString(",") { "0x" + it.value.addr.toString(16) } +
                " nb=" + neighbours(node).joinToString(",") { "0x" + it.value.addr.toString(16) + "[" + it.javaClass.simpleName + "]" })
            if (!visitedNodes.add(node)) continue
            val addr = node.value.addr
            if (!nodes.containsKey(addr)) {
                nodes[addr] = node
                blocks[addr] = node.value
                order.add(addr)
            }
            for (next in neighbours(node)) stack.addLast(next)
        }

        for (node in visitedNodes) {
            val addr = node.value.addr
            val out = succ.getOrPut(addr) { LinkedHashSet() }
            for (next in neighbours(node)) {
                val target = next.value.addr
                if (nodes.containsKey(target) && target != addr) out.add(target)
            }
        }

        repairRegionExits()
        refineLoopSuccessors()

        for ((addr, outs) in succ) {
            for (target in outs) pred.getOrPut(target) { LinkedHashSet() }.add(addr)
        }
        for (addr in nodes.keys) pred.getOrPut(addr) { LinkedHashSet() }
    }

    private fun neighbours(node: BlockNode): List<BlockNode> {
        val list = ArrayList<BlockNode>()
        for (succNode in method.successors(node)) list.add(succNode.getUpdatedNode())
        when (node) {
            is IfBlockNode -> {
                node.getThenNode()?.let { list.add(it.getUpdatedNode()) }
                node.getElseNode()?.let { list.add(it.getUpdatedNode()) }
            }

            is WhileBlockNode -> {
                list.add(node.getLoopNode().getUpdatedNode())
                node.getFollowNode()?.let { list.add(it.getUpdatedNode()) }
                // WHILE_TRUE 的 loop 就是 header 自己, 而 header 已被结构化替换成这个 while 节点,
                // getUpdatedNode() 解析回自己, 按对象去重时直接跳过, 循环体再也展不开
                // (retirement2 的 do-while 体 17 个块全不在图里, 拆分/传播/死值消除等于没跑)。
                // findLoop 记下的回边路径就是循环体上的块, 照它补回来。
                // 只连循环体的入口: 回边路径记的是 header → … → latch 这一串, 第二个才是体的入口。
                // 把整条路径都连成 header 的后继会造出不存在的边, 到达定义随之过度合并
                // (stringarray 的 rcx 十个定义并成一个版本, String 变量被赋了 int)。
                for (route in node.header.loopRoutes.values) route.getOrNull(1)?.let { list.add(it.getUpdatedNode()) }
                node.altLoop?.let { list.add(it.getUpdatedNode()) }
            }

            is LatchBlockNode -> list.add(node.whileNode.header.getUpdatedNode())
            is ContinueBlockNode -> list.add(node.whileNode.header.getUpdatedNode())
            is BreakBlockNode -> node.whileNode.getFollowNode()?.let { list.add(it.getUpdatedNode()) }
        }
        return list
    }

    private class Region(val entries: List<Long>, val follow: Long) {
        val members = LinkedHashSet<Long>()
    }

    private fun repairRegionExits() {
        val regions = ArrayList<Region>()
        for (node in visitedNodes) {
            val follow = when (node) {
                is IfBlockNode -> node.getFollowNode()
                is WhileBlockNode -> node.getFollowNode()
                else -> null
            } ?: continue
            if (!nodes.containsKey(follow.value.addr)) continue

            val entries = ArrayList<Long>()
            when (node) {
                is IfBlockNode -> {
                    node.getThenNode()?.let { entries.add(it.getUpdatedNode().value.addr) }
                    node.getElseNode()?.let { entries.add(it.getUpdatedNode().value.addr) }
                }

                is WhileBlockNode -> {
                    entries.add(node.getLoopNode().getUpdatedNode().value.addr)
                    entries.add(node.value.addr)
                }

                else -> {}
            }

            val region = Region(entries.filter { nodes.containsKey(it) }, follow.value.addr)
            if (region.entries.isEmpty()) continue

            val stack = ArrayDeque<Long>()
            region.entries.forEach { stack.addLast(it) }
            while (stack.isNotEmpty()) {
                val addr = stack.removeLast()
                if (addr == region.follow) continue
                if (!region.members.add(addr)) continue
                succ[addr]?.forEach { stack.addLast(it) }
            }
            region.members.remove(region.follow)
            if (region.members.isNotEmpty()) regions.add(region)
        }

        if (regions.isEmpty()) return
        regions.sortBy { it.members.size }

        for (addr in nodes.keys) {
            val outs = succ.getOrPut(addr) { LinkedHashSet() }
            if (outs.isNotEmpty()) continue
            val node = nodes[addr] ?: continue
            if (node.value.lastInsn() is RetInsn) continue
            // 嵌套时取包含该块的最小区域
            val region = regions.firstOrNull { it.members.contains(addr) } ?: continue
            if (region.follow != addr) outs.add(region.follow)
        }
    }
}
