package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.BasicInsn
import io.vlinx.image.analyzer.ir1.stmt.AssignStmt
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.image.analyzer.ir1.stmt.IfStmt
import io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt
import io.vlinx.image.analyzer.ir1.stmt.WhileStmt
import io.vlinx.logging.Logger

/**
 * IR1 死值消除（Phase 3.7）。
 *
 * `print(x + ",")` 内联进来的 `Integer.stringSize`/`getChars`，拼接识别已经把 `getChars` 调用和
 * 缓冲区写入标成 removable、合成了 `x + ","`；剩下的位数阶梯（`if (x>=-9) {…}`、`rsi = rsi+rdi`）
 * 算出来的值只喂给那些已经被吃掉的语句。按数据流它们是死值，这里把它们也标成 removable。
 *
 * 判据只有一条：一条只写寄存器/栈槽、没有别的副作用的语句，它写的每个位置，方法里所有读它的
 * 语句都已经是 removable（或根本没人读），它就是死的。迭代到不动点。分支体全空的 if 一并收掉。
 * 不看内联栈 —— 帧记录只在安全点和调用点有，两条记录之间归属谁本来就是猜。
 *
 * 宁多算读、不少算：读取同时看语句文本和机器操作数。
 */
class DeadValueElimination(private val method: Method) {

    private val TOKEN = Regex("\\b[A-Za-z_][A-Za-z0-9_]*\\b")
    private val SLOT = Regex("^sp_\\d+$")
    private val RET = Regex("\\bret_\\d+\\b")

    private val arm64: Boolean by lazy {
        method.binaryFile is io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
    }

    /** 统计用 */
    var removedStmts = 0
        private set
    var foldedIfs = 0
        private set

    fun run() {
        val nodes = allNodes()
        val stmts = nodes.flatMap { it.value.getStmts().asSequence().toList() }
        if (stmts.isEmpty()) return

        // 每条语句读到的位置、写的位置（写只对"可标死"的语句算）
        val reads = HashMap<IR1Stmt, Set<String>>()
        val writes = HashMap<IR1Stmt, Set<String>>()
        for (st in stmts) {
            reads[st] = readsOf(st)
            writes[st] = removableWritesOf(st)
        }

        var changed = true
        var rounds = 0
        while (changed && rounds++ < 50) {
            changed = false
            // 活的读者：非 removable 语句读到的位置 → 读它的语句
            val liveReaders = HashMap<String, MutableSet<IR1Stmt>>()
            for (st in stmts) if (!st.removable) for (r in reads[st] ?: emptySet()) liveReaders.getOrPut(r) { HashSet() }.add(st)
            for (st in stmts) {
                if (st.removable) continue
                val w = writes[st] ?: continue
                if (w.isEmpty()) continue
                // 自己读自己(`rcx = rcx+r13`)不算有人读
                if (w.any { loc -> (liveReaders[loc] ?: emptySet<IR1Stmt>()).any { it !== st } }) continue
                st.removable = true
                st.deadValue = true
                removedStmts++
                changed = true
                Logger.INFO("  dead-value: 0x${st.insn.addr.toString(16)} ${st.brief().take(60)}")
            }
            // 分支体全空的 if：它的条件读的值也就没人要了
            for (node in nodes) {
                if (node !is IfBlockNode) continue
                val cond = node.value.lastStmt() as? IfStmt ?: continue
                if (cond.removable || cond is WhileStmt) continue
                if (!branchesAllDead(node)) continue
                cond.removable = true
                foldedIfs++
                changed = true
                Logger.INFO("  dead-value: fold if 0x${cond.insn.addr.toString(16)} ${cond.brief().take(60)}")
            }
        }
        if (removedStmts > 0 || foldedIfs > 0) {
            Logger.INFO("  dead-value elimination: $removedStmts statements, $foldedIfs ifs")
        }
        // NIA_SPLIT_DEBUG=1: 没标死的候选, 把它写的位置的活读者列出来
        if (System.getenv("NIA_SPLIT_DEBUG") == "1") {
            for (st in stmts) {
                if (st.removable) continue
                val w = writes[st] ?: continue
                if (w.isEmpty()) continue
                val readers = stmts.filter { r -> !r.removable && r !== st && (reads[r] ?: emptySet()).any { it in w } }
                Logger.INFO("    dead-value? 0x${st.insn.addr.toString(16)} ${st.brief().take(40)} writes=$w readers=" +
                    readers.joinToString(" | ") { "0x${it.insn.addr.toString(16)} ${it.brief().take(40)}" })
            }
        }
    }

    /** then/else 两支到汇合点为止，一条非 removable 语句都没有、也没有循环 */
    private fun branchesAllDead(node: IfBlockNode): Boolean {
        val stop = HashSet<BlockNode>()
        node.getFollowNode()?.let { stop.add(it) }
        stop.add(node)
        fun subgraphDead(start: BlockNode?): Boolean {
            if (start == null) return true
            val visited = HashSet<BlockNode>()
            val stack = ArrayDeque<BlockNode>()
            stack.addLast(start)
            while (stack.isNotEmpty()) {
                val n = stack.removeLast()
                if (n in stop || !visited.add(n)) continue
                if (n is WhileBlockNode) return false
                for (st in n.value.getStmts()) if (!st.removable) return false
                if (n is IfBlockNode) {
                    n.getThenNode()?.let { stack.addLast(it) }
                    n.getElseNode()?.let { stack.addLast(it) }
                    n.getFollowNode()?.let { stack.addLast(it) }
                }
                for (s in method.successors(n)) stack.addLast(s)
                if (visited.size > 64) return false
            }
            return true
        }
        return subgraphDead(node.getThenNode()) && subgraphDead(node.getElseNode())
    }

    /**
     * 这条语句"可以被标死"时写的位置；有副作用（调用、内存写入、返回值捕获）返回空集，
     * 表示它永远不标。
     */
    private fun removableWritesOf(st: IR1Stmt): Set<String> {
        when (st) {
            is AssignStmt -> {
                val lhs = st.variable.toString().trim()
                val loc = locationOf(lhs) ?: return emptySet()   // 左边是内存位置：有副作用
                val v = st.value?.toString() ?: ""
                if (RET.containsMatchIn(v)) return emptySet()    // 返回值捕获用，不动
                return setOf(loc)
            }
            is UnresolvedStmt -> {
                val insn = st.insn as? BasicInsn ?: return emptySet()
                val effect = InsnWriteEffects.of(insn.opcode, insn.opStr, arm64) ?: return emptySet()
                // 目的操作数是内存（第一个操作数带方括号）的指令有副作用，不动
                if (insn.opStr.split(',').firstOrNull()?.contains('[') == true) return emptySet()
                // 机器操作数只知道寄存器; 拆分改写过的文本里写着版本名(`cmovne rax_v7, r13`),
                // 写的就是那个版本, 按文本对上, 否则读者读 rax_v7 而这里记 rax, 永远对不上
                val versionsInText = TOKEN.findAll(st.brief()).mapNotNull { m -> locationOf(m.value) }
                    .associateBy { RegisterLiveRangeSplitter.baseRegister(it) }
                val w = effect.writes.mapNotNull { RegisterLiveRangeSplitter.topRegister(it) }
                    .map { versionsInText[it] ?: it }
                if (w.isEmpty()) return emptySet()
                return w.toSet()
            }
            else -> return emptySet()
        }
    }

    private fun readsOf(st: IR1Stmt): Set<String> {
        val out = HashSet<String>()
        val text = when (st) {
            is AssignStmt -> {
                val lhs = st.variable.toString().trim()
                val lhsPart = if (locationOf(lhs) != null) "" else lhs
                "$lhsPart ${st.value}"
            }
            else -> st.brief()
        }
        for (m in TOKEN.findAll(maskLiterals(text))) locationOf(m.value)?.let { out.add(it) }
        // 机器操作数：内存基址/变址、部分宽度写入
        val raw: Pair<String, String>? = when (val insn = st.insn) {
            is BasicInsn -> insn.opcode to insn.opStr
            is AssignInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
            else -> null
        }
        if (raw != null) {
            // 机器操作数只知道寄存器, 不知道版本。语句文本里已经写着这个寄存器的某个版本时,
            // 读的就是那个版本(文本那一步已经记上了), 不再往基础名上记 —— 否则基础名那个版本
            // 会被所有读 ecx 的指令"读到", 永远死不了(fibonacci1 的 `rcx = Class{[B}_1` 实测)。
            val basesInText = out.map { RegisterLiveRangeSplitter.baseRegister(it) }.toSet()
            InsnWriteEffects.of(raw.first, raw.second, arm64)?.reads?.forEach { r ->
                RegisterLiveRangeSplitter.topRegister(r)?.let { if (it !in basesInText) out.add(it) }
            }
        }
        return out
    }

    /** 寄存器（含拆分版本名）或栈槽 */
    private fun locationOf(name: String): String? {
        RegisterLiveRangeSplitter.locationOf(name)?.let { return it }
        val base = RegisterLiveRangeSplitter.baseRegister(name)
        if (base != name && RegisterLiveRangeSplitter.topRegister(base) == base) return name
        return null
    }

    private fun maskLiterals(text: String): String {
        if (!text.contains('"')) return text
        val sb = StringBuilder(text)
        var i = 0
        while (i < sb.length) {
            if (sb[i] != '"') { i++; continue }
            var j = i + 1
            while (j < sb.length && sb[j] != '"') { sb[j] = '#'; j++ }
            if (j >= sb.length) break
            i = j + 1
        }
        return sb.toString()
    }

    private fun allNodes(): List<BlockNode> {
        val result = ArrayList<BlockNode>()
        val visited = HashSet<BlockNode>()
        fun walk(start: BlockNode) {
            for (node in method.depthFirstPreOrder(start)) {
                if (!visited.add(node)) continue
                result.add(node)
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
        return result
    }
}
