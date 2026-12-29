package io.vlinx.image.analyzer.ir0.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.binfile.block.BlockCfg
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.IR0Insn

/**
 * 反向活跃变量分析：判断每条寄存器赋值写下的值，之后还有没有人读。
 *
 * `LIVE_out(块) = 所有后继块 LIVE_in 的并集`，块内从后往前逐条推。
 * 一条寄存器赋值是死的，当且仅当它写的寄存器不在该点的 LIVE_out 里 ——
 * 也就是从这里出发的**每一条**路径上，这个值都在被读到之前又被覆盖掉了。
 *
 * 用途：给路径枚举没覆盖到的指令兜底。路径枚举有递归深度、总访问次数、
 * 路由条数三道预算，分支一多就有块一条路径都走不到，那时原先的兜底是"没走到就删"。
 * 不动点算的是全部路径，没有预算，也就没有"走不到"这回事。
 *
 * 三条保守处理，都是"没有证据就不判死"：
 * - 循环体内的寄存器赋值不判死（下一次迭代会读到）；
 * - 图上没有出边、又不是以返回指令结尾的块，说明边没补全，把它的 LIVE_out 当成未知，
 *   这个"未知"还要一路往前传，沿途一条都不判死；
 * - 迭代没收敛就整个放弃，不拿半成品的活跃集去删语句。
 */
class RegisterLiveness(
    private val method: Method,
    private val dataRegisters: List<String>
) {

    /** 指令地址 → 这条寄存器赋值是不是死存储。没有结论的指令不在表里。 */
    val deadAssigns = HashMap<Long, Boolean>()

    /** Positive read evidence, distinct from an unknown exit's conservative veto. */
    val liveAssigns = HashSet<Long>()

    /** 出边没补全的块数，用于日志 */
    var unknownExits = 0
        private set

    companion object {
        /**
         * "这里往后是什么都不知道"。
         *
         * 挑一个不可能跟寄存器名撞上的串当标记。带上它的活跃集一路往前传，
         * 沿途的赋值一条都不判死。
         */
        private const val ANY = "<any>"
    }

    /** 一条指令解析出来的读写变量名，解析一次存下来，不动点迭代时反复用 */
    private class InsnFacts(
        val insn: IR0Insn,
        val assign: String,
        val values: Set<String>,
        val target: String?
    )

    private val factsByBlock = HashMap<Long, List<InsnFacts>>()

    fun run() {
        val cfg = BlockCfg.build(method)
        if (cfg.blocks.isEmpty()) return

        for ((addr, block) in cfg.blocks) factsByBlock[addr] = parse(block)

        val unknown = cfg.order.filter { cfg.isUnknownExit(it) }.toSet()
        unknownExits = unknown.size

        val liveIn = HashMap<Long, Set<String>>()
        for (addr in cfg.order) liveIn[addr] = emptySet()

        fun liveOutOf(addr: Long): Set<String> {
            if (unknown.contains(addr)) return setOf(ANY)
            val out = HashSet<String>()
            for (s in cfg.succ[addr] ?: emptySet<Long>()) out.addAll(liveIn[s] ?: emptySet())
            return out
        }

        var changed = true
        var rounds = 0
        while (changed && rounds < 1000) {
            changed = false
            rounds++
            for (addr in cfg.order.asReversed()) {
                val result = transfer(cfg.blocks[addr]!!, factsByBlock[addr]!!, liveOutOf(addr), null)
                if (result != liveIn[addr]) {
                    liveIn[addr] = result
                    changed = true
                }
            }
        }
        if (changed) return

        for (addr in cfg.order) {
            transfer(cfg.blocks[addr]!!, factsByBlock[addr]!!, liveOutOf(addr)) { insn, dead ->
                deadAssigns[insn.addr] = dead
            }
        }
    }

    private fun parse(block: Block): List<InsnFacts> {
        val list = ArrayList<InsnFacts>(block.insns.size)
        for (insn in block.insns) {
            val visitor = try {
                block.analyzeAssignAndValues(insn)
            } catch (t: Throwable) {
                null
            }
            val target = if (insn is AssignInsn) insn.variable.toString() else null
            list.add(InsnFacts(insn, visitor?.assign ?: "", visitor?.values ?: emptySet(), target))
        }
        return list
    }

    /**
     * 块内从后往前推一遍，返回块入口处的活跃集。
     * [mark] 不为空时顺带把每条寄存器赋值的死活标出来。
     */
    private fun transfer(
        block: Block,
        facts: List<InsnFacts>,
        liveOut: Set<String>,
        mark: ((AssignInsn, Boolean) -> Unit)?
    ): Set<String> {
        val live = HashSet(liveOut)
        for (f in facts.asReversed()) {
            if (f.insn.removable) continue
            var dead = false
            if (f.insn is AssignInsn) {
                // 只有对寄存器的赋值才谈得上删；写内存、写栈槽一律保留
                if (f.target != null && !block.inLoop && dataRegisters.contains(f.target)) {
                    dead = !live.contains(ANY) && !live.contains(f.target)
                }
                if (mark != null && f.target in live) liveAssigns.add(f.insn.addr)
                mark?.invoke(f.insn, dead)
            }
            live.remove(f.assign)
            if (!dead) live.addAll(f.values)
        }
        return live
    }
}
