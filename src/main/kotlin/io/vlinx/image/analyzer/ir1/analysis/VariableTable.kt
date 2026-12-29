package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.ir1.stmt.AssignStmt
import io.vlinx.image.analyzer.ir1.stmt.CallStmt
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.logging.Logger

/**
 * 变量表：一个方法里每个存储位置对应哪个 Java 变量。
 *
 * 存储位置就是 IR1 语句里出现的名字 —— 栈槽 `sp_68`、寄存器版本 `rcx`/`rcx_v3`、
 * 返回值 `ret_2`。活跃区间拆分（Phase 3.5）之后，每个名字在整个方法里只表示一个值，
 * 所以每个名字对应一个变量，名字和类型在这里一次定死。
 *
 * 之前代码生成是按文本猜变量身份的：循环里见到 `reg = sp_N` 就把 reg 当 varN 用到整个循环，
 * 返回值捕获给寄存器挂别名，最后再把没认出来的寄存器名编号。猜错就是张冠李戴
 * （fibonacci2 里 `rcx = sp_68; rcx = rcx-1` 被写成 `var68--`）。有了这张表，
 * 寄存器与栈槽之间的拷贝照实输出，可读性交给拷贝传播和死存储消除。
 *
 * 判据只有 IR1 里的名字、定义语句的类型和地址，不看方法名、字面量。
 */
class VariableTable private constructor(private val method: Method) {

    enum class Kind { SLOT, REGISTER, RETURN }

    class Entry(
        val location: String,
        var name: String,
        var type: String,
        val kind: Kind,
        val firstDefAddr: Long
    ) {
        override fun toString() = "$location -> $name : $type ($kind @0x${firstDefAddr.toString(16)})"
    }

    private val entries = LinkedHashMap<String, Entry>()

    /** 存储位置名 → 变量名；不在表里返回 null */
    fun nameOf(location: String): String? = entries[location]?.name

    fun entryOf(location: String): Entry? = entries[location]

    fun all(): Collection<Entry> = entries.values

    /**
     * 给一个存储位置改名。返回值捕获会把 `rax` 那个版本叫成栈槽的名字（`var76`）——
     * 意思是"这个版本就是这个变量"，而不是"rax 此刻等于 var76"。
     */
    fun rename(location: String, newName: String) {
        entries[location]?.name = newName
    }

    companion object {
        private val SLOT = Regex("^sp_(\\d+)$")
        private val RET = Regex("^ret_(\\d+)$")
        private val TOKEN = Regex("\\b[A-Za-z_][A-Za-z0-9_]*\\b")

        fun build(method: Method): VariableTable {
            val table = VariableTable(method)
            table.collect()
            return table
        }
    }

    private fun collect() {
        val stmts = allStatements()

        // 第一遍：把出现过的存储位置名收齐，记下第一个定义点和类型
        val firstDef = LinkedHashMap<String, Long>()
        val typeOf = HashMap<String, String>()
        val seen = LinkedHashSet<String>()
        fun note(location: String, addr: Long, type: String?) {
            seen.add(location)
            if (!firstDef.containsKey(location)) firstDef[location] = addr
            if (type != null && type.isNotBlank() && type != "unknown" && !typeOf.containsKey(location)) {
                typeOf[location] = type
            }
        }
        for (stmt in stmts) {
            val addr = stmt.insn.addr
            if (stmt is AssignStmt) {
                val lhs = stmt.variable.toString().trim()
                locationOf(lhs)?.let { note(it, addr, stmt.type()) }
            }
            if (stmt is CallStmt) {
                val ret = "ret_${stmt.insn.retValue.sequence}"
                note(ret, addr, stmt.retValue.type)
            }
            for (m in TOKEN.findAll(maskLiterals(stmt.brief()))) {
                locationOf(m.value)?.let { if (!seen.contains(it)) note(it, Long.MAX_VALUE, null) }
            }
        }

        // 第二遍：起名。栈槽 sp_N → varN（代码生成到处按这个形状认，不动）；
        // 返回值 ret_N → retN；寄存器版本从最大槽号往上编，避开槽号，
        // 顺序与原来 Pass 11 一致（rax 一档、rN 一档、xmm 一档，档内按名字），保证编号稳定。
        var maxSlot = 0
        for (loc in seen) SLOT.find(loc)?.let { maxSlot = maxOf(maxSlot, it.groupValues[1].toInt()) }
        for (loc in seen) {
            SLOT.find(loc)?.let {
                entries[loc] = Entry(loc, "var${it.groupValues[1]}", typeOf[loc] ?: "", Kind.SLOT, firstDef[loc] ?: Long.MAX_VALUE)
            }
            RET.find(loc)?.let {
                entries[loc] = Entry(loc, "ret${it.groupValues[1]}", typeOf[loc] ?: "", Kind.RETURN, firstDef[loc] ?: Long.MAX_VALUE)
            }
        }
        val registers = seen.filter { !SLOT.matches(it) && !RET.matches(it) }.sortedWith(compareBy(
            { RegisterLiveRangeSplitter.baseRegister(it).let { base -> when {
                base.startsWith("r") && base.length == 3 && base[1] in "abcds" -> 0
                base.startsWith("r") && base.length <= 3 && base[1].isDigit() -> 1
                base.startsWith("r") && base[1].isDigit() -> 2
                base.startsWith("xmm") -> 4
                else -> 5
            } } },
            { it }
        ))
        var next = maxSlot + 1
        for (loc in registers) {
            entries[loc] = Entry(loc, "var${next++}", typeOf[loc] ?: "", Kind.REGISTER, firstDef[loc] ?: Long.MAX_VALUE)
        }
    }

    /** 归一到存储位置名：寄存器别名归到 64 位版本名，栈槽和返回值用自己的名字 */
    private fun locationOf(name: String): String? {
        RegisterLiveRangeSplitter.locationOf(name)?.let { return it }
        if (RET.matches(name)) return name
        // 拆分出来的版本名 rcx_v3：基础名是寄存器就认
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
        return statements.sortedBy { it.insn.addr }
    }

    fun log() {
        Logger.INFO("    variable table: ${entries.size} entries")
        // 明细跟拆分器共用一个调试开关
        if (System.getenv("NIA_SPLIT_DEBUG") == "1") for (e in entries.values) Logger.INFO("      $e")
    }
}
