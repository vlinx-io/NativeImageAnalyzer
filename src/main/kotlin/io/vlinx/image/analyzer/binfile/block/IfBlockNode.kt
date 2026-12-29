package io.vlinx.image.analyzer.binfile.block

import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir1.stmt.IfStmt
import io.vlinx.image.analyzer.util.ConditionUtils


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-12-31
 * @version 1.0.0
 */

class IfBlockNode(val method: Method, val header: BlockNode) :
    BlockNode(header.value) {

    lateinit var type: Type
    private var thenNode: BlockNode? = null
    private var elseNode: BlockNode? = null

    // if结构体外结点
    var follow: BlockNode? = null

    enum class Type {
        IF,
        IF_THEN_ELSE,
        IF_GOTO_ELSE,
        INVALID_IF
    }

    init {
        nodeInit()
    }


    private fun nodeInit() {
        // 如果direct是cond的子孙节点，则direct为follow，为if结构
        // 如果direct不是follow，则为if-else结构，找出cond与direct共同的子孙节点，则该节点为follow
        val original = method.originalIfEdges[header.value.addr].takeUnless { header.value.inLoop }
        val cond = method.condSuccessor(header) ?: original?.first?.let { method.getBlockNode(it) }
        val direct = method.directSuccessor(header) ?: original?.second?.let { method.getBlockNode(it) }

        // 正规的if，cond与direct都是要存在的
        if (direct == null || cond == null) {
            this.type = Type.INVALID_IF
            return
        }

        // 先延着cond节点走一遍
        val route = ArrayList<BlockNode>()
        var dfs = method.depthFirstPreOrder(cond)
        dfs.forEach { route.add(it) }

        val set = route.toSet()
        dfs = method.depthFirstPreOrder(direct)
        val directRoute = ArrayList<BlockNode>()
        // 再延着else节点走，第一个相交的节点就是follow节点
        run loop@{
            dfs.forEach {
                directRoute.add(it)
                if (set.contains(it)) {
                    this.follow = it
                    return@loop
                }
            }
        }

        // The first DFS intersection can be a default arm reached only on
        // some paths. Replace such a candidate only with a proved normal
        // postdominator from the graph before structural edge removal.
        val post = method.normalPostdominators
        val current = this.follow
        if (current != null && post != null && header.value.addr in post.sets &&
            current.value.addr !in post.sets.getValue(header.value.addr)) {
            val proved = post.immediate(header.value.addr)?.let { method.getBlockNode(it) }
            if (proved != null && !header.value.inLoop) this.follow = proved
        }

        if (header.value.addr in method.multiTailLoopBlocks) {
            val nodes = method.getCFGNodes().toSet()
            val edges = nodes.associateWith { method.successors(it).filter { next -> next in nodes }.toSet() }
            val native = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(method)
            val exits = nodes.filter { edges[it].isNullOrEmpty() &&
                (native == null || !io.vlinx.image.analyzer.ir1.analysis.NativeNaturalLoop.throwOnly(native, it.value.addr)) }.toSet()
            val localPost = io.vlinx.image.analyzer.ir1.analysis.NormalPostdominators(edges, exits)
            this.follow = localPost.immediate(header)
        }

        // 如果找不到follow节点，则说明这个if来自while，存在continue或者break这类的goto语句
        if (this.follow == null) {
            this.thenNode = cond
            this.elseNode = direct

            // 很特殊的一种类型
            if (this.thenNode == null && this.elseNode != null) {
                this.type = Type.IF_GOTO_ELSE
            } else if (this.thenNode != null && this.elseNode == null) {
                this.type = Type.IF
            } else {
                this.type = Type.IF_THEN_ELSE
            }
        } else {
            // follow节点为direct节点，则为普通的if型
            if (this.follow!!.value.addr == direct.value.addr) {
                this.type = Type.IF
                this.thenNode = cond!!
                this.follow = direct
            } else if (this.follow!!.value.addr == cond.value.addr) {
                // folow节点为cond节点，则为if-else型，需要对if语句做翻转，转换为普通if型
                val ifInsn = this.header.value.lastInsn() as IfInsn
                ifInsn.symbol = ConditionUtils.oppositeSymbol(ifInsn.symbol)
                ifInsn.target = direct.value.addr
                this.thenNode = direct
                this.elseNode = cond
                this.type = Type.IF
            } else {
                // 剩下的就是if-then-else型
                this.type = Type.IF_THEN_ELSE
                this.thenNode = cond
                this.elseNode = direct
            }

            val pres = LinkedHashSet<BlockNode>()
            pres.clear()
            pres.addAll(method.predecessors(this.follow!!))
            // 只移除来自当前if结构内部节点到follow的边
            // 不移除来自外部结构的边，避免破坏不相关结构（如同级while循环）的连接
            val ifInternalNodes = HashSet<BlockNode>()
            ifInternalNodes.add(header)
            route.forEach { ifInternalNodes.add(it) }
            method.depthFirstPreOrder(direct).forEach { ifInternalNodes.add(it) }
            ifInternalNodes.remove(this.follow)
            pres.filter { ifInternalNodes.contains(it) }.forEach {
                method.removeEdge(it, this.follow!!)
            }

            // 重建与follow的连接
            method.putEdge(this, this.follow!!)
        }

        // 把与header的连接，都转移到自身
        val pres = LinkedHashSet<BlockNode>()
        pres.addAll(method.predecessors(this.header))
        pres.forEach {
            method.removeEdge(it, this.header)
            method.putEdge(it, this)
        }

        // 切断header与后续节点的连接
        val successors = LinkedHashSet<BlockNode>()
        successors.addAll(method.successors(this.header))
        successors.forEach { method.removeEdge(this.header, it) }

        method.addCFGNode(this)
        method.addBlockNode(this.header.value.addr, this)
    }

    override fun toString(): String {
        return "${type}_0x${header.value.addr.toString(16)}"
    }

    fun getThenNode(): BlockNode? {
        this.thenNode = this.thenNode?.getUpdatedNode()
        return this.thenNode
    }

    fun getElseNode(): BlockNode? {
        this.elseNode = this.elseNode?.getUpdatedNode()
        return this.elseNode
    }

    fun getFollowNode(): BlockNode? {
        this.follow?.let { return it.getUpdatedNode() }
        return null
    }

    override fun getIR1(level: Int, breif: Boolean): String {

        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()

        for (stmt in this.header.value.getStmts()) {
            if (stmt == this.header.value.lastStmt() && stmt is IfStmt) {
                break
            }
            if (breif) {
                builder.appendLine(tab + stmt.brief())
            } else {
                builder.appendLine(tab + stmt.toString())
            }

        }

        if (this.header.value.lastStmt()?.removable == true) {
            return builder.toString()
        }

        if (this.header.value.lastStmt() is IfStmt && (this.header.value.lastStmt() as IfStmt).removeThen) {
            if (type == Type.IF_THEN_ELSE) {
                builder.append(
                    method.getIR1(
                        getElseNode()!!,
                        level,
                        HashSet<BlockNode>(),
                        breif
                    )
                )
            }
            return builder.toString()
        }

        if (this.header.value.lastStmt() is IfStmt) {
            if (breif) {
                builder.appendLine(tab + this.header.value.lastStmt()!!.brief())
            } else {
                builder.appendLine(tab + this.header.value.lastStmt().toString())
            }

        }

        // 由于thenNode与elseNode，还有可能被处理变成别的节点，所以这里需要从blockNodes中更新出最新的节点
        this.thenNode = this.thenNode?.getUpdatedNode()
        this.elseNode = this.elseNode?.getUpdatedNode()

//        val blockStr = this.header.value.getIR1().trimEnd('\n')
//        blockStr.lines().forEach {
//            builder.appendLine("$tab$it")
//        }

//        builder.append("${tab}${this.header.value.toDetailedString(brief, showRemovable)}")
        builder.appendLine("$tab{")
        builder.append(
            method.getIR1(
                getThenNode()!!,
                level + 1,
                HashSet<BlockNode>(),
                breif
            )
        )
        builder.appendLine("$tab}")

        if (type == Type.IF_THEN_ELSE) {
            builder.appendLine("${tab}else\n${tab}{")
            builder.append(
                method.getIR1(
                    getElseNode()!!,
                    level + 1,
                    HashSet<BlockNode>(),
                    breif
                )
            )
            builder.appendLine("$tab}")
        } else if (type == Type.IF_GOTO_ELSE) {
            builder.append(
                method.getIR1(
                    getElseNode()!!,
                    level,
                    HashSet<BlockNode>(),
                    breif
                )
            )
        }

        return builder.toString()
    }

    override fun getIR0(brief: Boolean, showRemovable: Boolean, level: Int): String {
        // 由于thenNode与elseNode，还有可能被处理变成别的节点，所以这里需要从blockNodes中更新出最新的节点
        this.thenNode = this.thenNode?.getUpdatedNode()
        this.elseNode = this.elseNode?.getUpdatedNode()

        var tab = ""
        for (i in 0 until level) {
            tab += "\t"
        }

        val builder = StringBuilder()

        if (!brief) {
            builder.appendLine("$tab$this:")
        }

        val blockStr = this.header.value.getIR0(brief, showRemovable).trimEnd('\n')
        blockStr.lines().forEach {
            builder.appendLine("$tab$it")
        }

//        builder.append("${tab}${this.header.value.toDetailedString(brief, showRemovable)}")
        builder.appendLine("$tab{")
        builder.append(
            method.getIR0(
                getThenNode()!!,
                level + 1,
                brief,
                showRemovable,
                HashSet<BlockNode>()
            )
        )
        builder.appendLine("$tab}")

        if (type == Type.IF_THEN_ELSE) {
            builder.appendLine("${tab}else\n${tab}{")
            builder.append(
                method.getIR0(
                    getElseNode()!!,
                    level + 1,
                    brief,
                    showRemovable,
                    HashSet<BlockNode>()
                )
            )
            builder.appendLine("$tab}")
        } else if (type == Type.IF_GOTO_ELSE) {
            builder.append(
                method.getIR0(
                    getElseNode()!!,
                    level,
                    brief,
                    showRemovable,
                    HashSet<BlockNode>()
                )
            )
        }

        return builder.toString()
    }

}