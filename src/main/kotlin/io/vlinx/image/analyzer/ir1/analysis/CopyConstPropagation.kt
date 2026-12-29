package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.BlockCfg
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.BasicInsn
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.insn.CmpInsn
import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir1.stmt.AssignStmt
import io.vlinx.image.analyzer.ir1.stmt.CallStmt
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.image.analyzer.ir1.stmt.IfStmt
import io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt
import io.vlinx.image.analyzer.ir1.variable.UnresolvedVariable
import io.vlinx.logging.Logger

/**
 * IR1 拷贝与常量传播（Phase 3.8）。
 *
 * 一处读取只有一个到达定义、那个定义是 `L = 常量` 或 `L = M` 且 M 从定义点到读取点没被改过，
 * 就把读取换成右边。换完的拷贝没人读了，交给死值消除（3.7）。
 *
 * 判据是到达定义，算法与 [RegisterLiveRangeSplitter] 相同；写入/读取的判定也相同
 * （`InsnWriteEffects` + 语句文本）。指令表里没有的指令出现一次，整个方法不做。
 * 代码生成里按文本猜的拷贝传播（Pass 7.5、单次使用拷贝内联、寄存器搬运清理）
 * 是它要替掉的东西。
 */
class CopyConstPropagation(private val method: Method) {

    private val TOKEN = Regex("\\b[A-Za-z_][A-Za-z0-9_]*\\b")
    private val NUMBER = Regex("^-?\\d+$")
    private val debug = System.getenv("NIA_SPLIT_DEBUG") == "1"
    private val RET = Regex("\\bret_\\d+\\b")

    private val arm64: Boolean by lazy {
        method.binaryFile is io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
    }

    var replacements = 0
        private set

    private class Item(val stmt: IR1Stmt, val addr: Long, val writes: List<String>, val blind: String?) {
        val defIds = ArrayList<Int>()
    }

    private class Def(val id: Int, val location: String, val stmt: IR1Stmt?)

    private val defs = ArrayList<Def>()
    private val itemsByBlock = HashMap<Long, List<Item>>()

    fun run() {
        val cfg = try { BlockCfg.build(method) } catch (t: Throwable) { return }
        if (cfg.blocks.isEmpty()) return
        var round = 0
        while (round++ < 4) {
            if (!propagateOnce(cfg)) break
        }
        if (replacements > 0) Logger.INFO("  copy/const propagation: $replacements replacements")
    }

    /** 做一轮：算到达定义，逐条语句替换。返回有没有替换 */
    private fun propagateOnce(cfg: BlockCfg): Boolean {
        defs.clear(); itemsByBlock.clear()
        val locations = LinkedHashSet<String>()
        for (addr in cfg.order) {
            val items = ArrayList<Item>()
            for (st in cfg.blocks[addr]!!.getStmts()) {
                val w = writesOf(st)
                if (w == null) {
                    Logger.INFO("  copy/const propagation: unmodeled instruction at 0x${st.insn.addr.toString(16)}, method skipped")
                    return false
                }
                items.add(Item(st, st.insn.addr, w, null))
                locations.addAll(w)
                locations.addAll(readsOf(st))
            }
            items.sortBy { it.addr }
            itemsByBlock[addr] = items
        }
        val entryIds = HashMap<String, Int>()
        for (loc in locations) { val d = Def(defs.size, loc, null); defs.add(d); entryIds[loc] = d.id }
        for (addr in cfg.order) for (item in itemsByBlock[addr]!!) for (loc in item.writes) {
            val d = Def(defs.size, loc, item.stmt); defs.add(d); item.defIds.add(d.id)
        }

        // 到达定义
        val inStates = HashMap<Long, HashMap<String, Set<Int>>>()
        val outStates = HashMap<Long, HashMap<String, Set<Int>>>()
        for (addr in cfg.order) { inStates[addr] = HashMap(); outStates[addr] = HashMap() }
        val entry = HashMap<String, Set<Int>>()
        for ((loc, id) in entryIds) entry[loc] = setOf(id)
        var changed = true; var rounds = 0
        while (changed && rounds++ < 200) {
            changed = false
            for (addr in cfg.order) {
                val newIn = HashMap<String, Set<Int>>()
                if (addr == cfg.rootAddr) newIn.putAll(entry)
                for (p in cfg.pred[addr] ?: emptySet()) for ((k, v) in outStates[p]!!) newIn[k] = (newIn[k] ?: emptySet()) + v
                val newOut = HashMap(newIn)
                for (item in itemsByBlock[addr]!!) for (id in item.defIds) newOut[defs[id].location] = setOf(id)
                if (newOut != outStates[addr]) { outStates[addr] = newOut; changed = true }
                inStates[addr] = newIn
            }
        }
        if (changed) return false

        // 逐条语句：读到的位置若只有一个到达定义且可传播，就替换
        var any = false
        for (addr in cfg.order) {
            val state = HashMap(inStates[addr]!!)
            for (item in itemsByBlock[addr]!!) {
                val st = item.stmt
                val map = HashMap<String, String>()
                for (loc in readsOf(st)) {
                    val reaching = state[loc] ?: setOf(entryIds[loc] ?: continue)
                    if (reaching.size != 1) continue
                    val d = defs[reaching.first()]
                    val dst = d.stmt as? AssignStmt ?: continue
                    if (dst === st) continue
                    val rhs = dst.value?.toString()?.trim() ?: continue
                    // `reg = ret_N` 紧跟调用的是返回值捕获, 不动; 但 `mov eax, [rsp+36]` 这种从栈槽装载、
                    // 槽的值被 IR0 折成 ret_N 的, 是普通拷贝 —— ret_N 是某次调用的结果, 之后不会再变,
                    // 直接当常量传(intarray: 循环头里 `rax = ret_0` 不传, 条件里的 rax 就没人声明)。
                    val isRet = RET.containsMatchIn(rhs)
                    if (isRet && !(RET.matches(rhs) && isMemoryLoad(dst))) continue
                    val heapInstance = dst.value as? InstanceInfo
                    val replacement = when {
                        NUMBER.matches(rhs) -> rhs
                        isRet -> rhs
                        // 镜像堆里已解码的对象引用是固定的地址；传播的是引用，绝不读取它的可变字段。
                        // 只接受 InstanceInfo 本体：ClassInstanceInfo 等子类可能表示运行时分配，
                        // 相同的 hub 不等于相同的实例，不能把它们当成常量。
                        // 参数、异常对象占位符的 offset/hubOffset 为 0，不是镜像堆常量。
                        heapInstance?.javaClass == InstanceInfo::class.java &&
                            heapInstance.offset > 0 && heapInstance.hubOffset > 0 -> rhs
                        // 字符串字面量同样是常量: `rax = " "; concat(rax, x)` 里的 rax 换成 " " 之后拼接识别才认得出
                        rhs.length >= 2 && rhs.startsWith("\"") && rhs.endsWith("\"") && rhs.indexOf('"', 1) == rhs.length - 1 -> rhs
                        locationOf(rhs) != null -> {
                            // M 从 D 到这里没被改过：两处的到达定义集合一样
                            val m = locationOf(rhs)!!
                            val here = state[m] ?: setOf(entryIds[m] ?: -1)
                            val there = stateAt(dst, cfg, inStates) ?: continue
                            if (here == (there[m] ?: setOf(entryIds[m] ?: -1))) m else continue
                        }
                        else -> continue
                    }
                    if (replacement == loc) continue
                    map[loc] = replacement
                    if (debug) Logger.INFO("    copy-prop @0x${st.insn.addr.toString(16)} ${st.brief().take(40)}: $loc -> $replacement (def @0x${dst.insn.addr.toString(16)} ${dst.brief().take(30)}, reaching=$reaching)")
                }
                if (map.isNotEmpty() && rewrite(st, map)) { any = true; replacements += map.size }
                for (id in item.defIds) state[defs[id].location] = setOf(id)
            }
        }
        return any
    }

    /** 语句的机器指令是从内存装载(`mov reg, [mem]` 一类) */
    private fun isMemoryLoad(st: AssignStmt): Boolean {
        val ori = (st.insn as? io.vlinx.image.analyzer.ir0.insn.AssignInsn)?.oriInsn ?: return false
        if (!ori.mnemonic.startsWith("mov") && !ori.mnemonic.startsWith("ldr")) return false
        val ops = ori.opStr.split(',')
        return ops.size == 2 && ops[1].contains('[') && !ops[0].contains('[')
    }

    /** 语句 D 执行之前的到达定义状态（沿本块从入口推到 D） */
    private fun stateAt(d: IR1Stmt, cfg: BlockCfg, inStates: HashMap<Long, HashMap<String, Set<Int>>>): Map<String, Set<Int>>? {
        for (addr in cfg.order) {
            val items = itemsByBlock[addr]!!
            if (items.none { it.stmt === d }) continue
            val state = HashMap(inStates[addr]!!)
            for (item in items) {
                if (item.stmt === d) return state
                for (id in item.defIds) state[defs[id].location] = setOf(id)
            }
        }
        return null
    }

    private fun rewrite(st: IR1Stmt, map: Map<String, String>): Boolean {
        var changed = false
        when (st) {
            is AssignStmt -> {
                val v = st.value?.toString() ?: return false
                val nv = rename(v, map)
                if (nv != v) { st.value = nv; changed = true }
                val lhs = st.variable.toString()
                if (locationOf(lhs.trim()) == null) {   // 内存位置里的下标/基址也是读
                    val nl = rename(lhs, map)
                    if (nl != lhs) {
                        val r = UnresolvedVariable(st.variable.type, nl); r.removable = st.variable.removable
                        st.variable = r; changed = true
                    }
                }
            }
            is IfStmt -> {
                val c = st.condition.toString(); val nc = rename(c, map)
                if (nc != c) { st.condition.items.clear(); st.condition.items.add(nc); changed = true }
            }
            is CallStmt -> {
                val b = st.brief(); val nb = rename(b, map)
                if (nb != b) { st.rewriteBrief(nb); changed = true }
                for (i in st.arguments.indices) {
                    val a = st.arguments[i]?.toString() ?: continue
                    val na = rename(a, map)
                    if (na != a) { st.arguments[i] = na; changed = true }
                }
            }
            is UnresolvedStmt -> {
                if (st.insn is BasicInsn) return false   // 原始指令文本里换名没有意义
                val b = st.brief(); val nb = rename(b, map)
                if (nb != b) { st.rewriteBrief(nb); changed = true }
            }
            else -> {}
        }
        return changed
    }

    private fun rename(text: String, map: Map<String, String>): String {
        if (text.isEmpty()) return text
        val out = StringBuilder(); var i = 0
        while (i < text.length) {
            val q = text.indexOf('"', i)
            val end = if (q < 0) text.length else q
            out.append(TOKEN.replace(text.substring(i, end)) { m -> map[m.value] ?: m.value })
            if (q < 0) break
            val close = text.indexOf('"', q + 1)
            if (close < 0) { out.append(text.substring(q)); break }
            out.append(text, q, close + 1); i = close + 1
        }
        return out.toString()
    }

    // ---------------------------------------------------------------- 写入/读取（与拆分器一致）

    private fun writesOf(st: IR1Stmt): List<String>? {
        if (st is CallStmt) return if (arm64) listOf("x0") else listOf("rax", "xmm0")
        val insn = st.insn
        val lhs = when {
            st is AssignStmt -> locationOf(st.variable.toString().trim())
            insn is AssignInsn -> locationOf(insn.variable.toString().trim())
            else -> null
        }
        val raw: Pair<String, String>? = when (insn) {
            is BasicInsn -> insn.opcode to insn.opStr
            is AssignInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
            is IfInsn -> insn.cmpInsn?.oriInsn?.let { it.mnemonic to it.opStr }
            is CmpInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
            is CallInsn -> "call" to ""
            else -> null
        }
        val out = LinkedHashSet<String>()
        lhs?.let { out.add(it) }
        if (raw != null) {
            val effect = InsnWriteEffects.of(raw.first, raw.second, arm64) ?: return null
            val versions = TOKEN.findAll(st.brief()).mapNotNull { locationOf(it.value) }
                .associateBy { RegisterLiveRangeSplitter.baseRegister(it) }
            for (w in effect.writes) RegisterLiveRangeSplitter.topRegister(w)?.let { out.add(versions[it] ?: it) }
        } else if (insn is BasicInsn) return null
        return out.toList()
    }

    private fun readsOf(st: IR1Stmt): Set<String> {
        val out = LinkedHashSet<String>()
        val text = if (st is AssignStmt) {
            val lhs = st.variable.toString().trim()
            (if (locationOf(lhs) != null) "" else lhs) + " " + (st.value?.toString() ?: "")
        } else st.brief()
        for (m in TOKEN.findAll(maskLiterals(text))) locationOf(m.value)?.let { out.add(it) }
        val raw: Pair<String, String>? = when (val insn = st.insn) {
            is BasicInsn -> insn.opcode to insn.opStr
            is AssignInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
            else -> null
        }
        if (raw != null) {
            val bases = out.map { RegisterLiveRangeSplitter.baseRegister(it) }.toSet()
            InsnWriteEffects.of(raw.first, raw.second, arm64)?.reads?.forEach { r ->
                RegisterLiveRangeSplitter.topRegister(r)?.let { if (it !in bases) out.add(it) }
            }
        }
        return out
    }

    private fun locationOf(name: String): String? {
        RegisterLiveRangeSplitter.locationOf(name)?.let { return it }
        val base = RegisterLiveRangeSplitter.baseRegister(name)
        if (base != name && RegisterLiveRangeSplitter.topRegister(base) == base) return name
        return null
    }

    private fun maskLiterals(text: String): String {
        if (!text.contains('"')) return text
        val sb = StringBuilder(text); var i = 0
        while (i < sb.length) {
            if (sb[i] != '"') { i++; continue }
            var j = i + 1
            while (j < sb.length && sb[j] != '"') { sb[j] = '#'; j++ }
            if (j >= sb.length) break
            i = j + 1
        }
        return sb.toString()
    }
}
