package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.binfile.block.BlockCfg
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.BasicInsn
import io.vlinx.image.analyzer.ir0.insn.BreakInsn
import io.vlinx.image.analyzer.ir0.insn.CallInsn
import io.vlinx.image.analyzer.ir0.insn.CmpInsn
import io.vlinx.image.analyzer.ir0.insn.ContinueInsn
import io.vlinx.image.analyzer.ir0.insn.IR0Insn
import io.vlinx.image.analyzer.ir0.insn.IfInsn
import io.vlinx.image.analyzer.ir0.insn.JccInsn
import io.vlinx.image.analyzer.ir0.insn.RetInsn
import io.vlinx.image.analyzer.ir1.stmt.AssignStmt
import io.vlinx.image.analyzer.ir1.stmt.CallStmt
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.image.analyzer.ir1.stmt.IfStmt
import io.vlinx.image.analyzer.ir1.stmt.UnresolvedStmt
import io.vlinx.image.analyzer.ir1.variable.UnresolvedVariable
import io.vlinx.logging.Logger

private typealias State = HashMap<String, LinkedHashSet<Int>>

/**
 * 寄存器活跃区间拆分。
 *
 * 一个寄存器在一个方法里会先后装完全不同的值：前半段是某个数组的一行，
 * 后半段是循环计数器。代码生成阶段拿寄存器名当变量名，两段就被并成同一个变量，
 * 输出里于是出现"拿数组跟 6 比大小"这种代码。
 *
 * 这里按定义点把它们拆开：先求出每处使用的到达定义集合，把"在某处使用上汇合"的
 * 定义并成同一个版本（并查集），剩下互不相干的版本各起一个名字。拆点在定义处，
 * 不在使用处 —— 在使用处拆的话，那一刻并不知道新变量的值是什么。
 *
 * 判据全部来自二进制经 IR0/IR1 提升后的事实：哪条语句写了寄存器、哪条语句读了它、
 * 块与块之间怎么连。不依赖方法名、字面量或任何样本特征。
 */
class RegisterLiveRangeSplitter(private val method: Method) {

    /** 一个版本：一组在使用点上汇合、因而必须共用一个名字的定义 */
    class Version(
        val register: String,
        var name: String,
        val defAddrs: MutableList<Long> = ArrayList(),
        val useAddrs: MutableList<Long> = ArrayList()
    ) {
        var fromEntry = false

        /**
         * 有几处使用是在语句文本上写着寄存器名的。
         *
         * 只有这些地方改名才改得到，也就是只有它们会把版本名带进输出。
         * 一处都没有的版本在输出里根本看不见，不该占着基础名。
         */
        var textUses = 0

        fun rangeStart(): Long = (defAddrs + useAddrs).minOrNull() ?: Long.MAX_VALUE
        fun rangeEnd(): Long = (defAddrs + useAddrs).maxOrNull() ?: Long.MIN_VALUE
    }

    /** 一个寄存器的拆分结果 */
    class RegisterSplit(val register: String, val versions: List<Version>)

    companion object {
        /** 版本名后缀。用下划线是为了让 `\brdx\b` 这类词边界匹配不到 `rdx_v2`。 */
        const val VERSION_SUFFIX = "_v"

        /** 语句/块规模上限：超过就不做拆分，避免在超大方法上做无谓的迭代 */
        private const val MAX_BLOCKS = 4000
        private const val MAX_DEFS = 20000

        /** 调试开关: NIA_SPLIT_DEBUG=1 时打印重建出的 CFG 与定义/使用 */
        private val DEBUG = System.getenv("NIA_SPLIT_DEBUG") == "1"

        /** IR0 自己合成的语句没有对应的机器指令，效果就是 IR1 写的那样 */
        private val NO_MACHINE_EFFECT = InsnWriteEffects.Effect(emptyList(), emptyList())

        /**
         * 参与拆分的 64 位寄存器。
         *
         * rsp、r14、r15 不在里面：SVM 编译出来的代码拿 r14 当线程基址、r15 当 TLAB 指针，
         * IR0 的 `shouldSkip` 直接把只涉及这三个寄存器的指令整条丢掉(它们不表示 Java 值)。
         * 丢掉的指令后面就看不见了，把它们当成普通寄存器跟踪，到达定义必然算漏。
         * 不跟踪它们既不损失什么(它们本来就不对应任何 Java 变量)，又去掉一整类盲点。
         */
        private val X86_TOP = listOf(
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
            "r8", "r9", "r10", "r11", "r12", "r13"
        )

        /**
         * 别名 → 64 位视图。eax 与 rax 是同一个寄存器的不同宽度视图，必须先归一。
         *
         * 只收 64/32 位与 rNw/rNb 这类不会跟普通单词撞名的写法。
         * 16 位和传统 8 位写法(ax/al/si/di/bp 等)一概不收 —— 实测 IR1 里的寄存器
         * 定义全是 64 位名, 收进来只会让 "dx" 这种两字母的词误判成寄存器。
         */
        private val TOP_BY_ALIAS: Map<String, String> = HashMap<String, String>().apply {
            for (top in X86_TOP) {
                put(top, top)
                if (top[1].isDigit()) {
                    put("${top}d", top); put("${top}w", top); put("${top}b", top)
                } else {
                    put("e${top.substring(1)}", top)
                }
            }
            for (i in 0..15) put("xmm$i", "xmm$i")
            // ARM64: wN 是 xN 的 32 位视图
            for (i in 0..30) { put("x$i", "x$i"); put("w$i", "x$i") }
        }

        /**
         * 出现在语句文本里、可能是寄存器的标识符。
         *
         * 两端的词边界不能省: 没有它, "0x10" 里的 "x10" 会被当成 ARM 的 x10 寄存器。
         */
        private val TOKEN = Regex("\\b[A-Za-z_][A-Za-z0-9_]*\\b")

        /** 栈槽名，形如 sp_48 */
        private val STACK_SLOT = Regex("^sp_(\\d+)$")
        private val SLOT_NUMBER = Regex("^sp_(\\d+)$")

        /** 归一到 64 位寄存器名；不是寄存器时返回 null */
        fun topRegister(name: String): String? = TOP_BY_ALIAS[name]

        /**
         * 归一到一个"存储位置"：寄存器归一到 64 位视图，栈槽用自己的名字。
         *
         * 栈槽跟寄存器一样会被复用 —— retirement 的 `sp_24` 先装 balance 的 0、
         * 再装 payment；stringarray 的 `sp_48` 一个人当了六个变量用。
         * 同一套活跃区间分析对两者都成立。
         */
        fun locationOf(name: String): String? {
            TOP_BY_ALIAS[name]?.let { return it }
            return if (STACK_SLOT.matches(name)) name else null
        }

        fun isStackSlot(name: String): Boolean = STACK_SLOT.matches(name)

        /** 把拆分后的名字还原成基础寄存器名：rdx_v2 → rdx */
        fun baseRegister(name: String): String {
            val idx = name.indexOf(VERSION_SUFFIX)
            if (idx <= 0) return name
            val suffix = name.substring(idx + VERSION_SUFFIX.length)
            if (suffix.isEmpty() || !suffix.all { it.isDigit() }) return name
            return name.substring(0, idx)
        }
    }

    // ---------------------------------------------------------------- 定义点

    /** 一个定义点。[stmt] 为空表示方法入口带进来的值（参数、调用约定送进来的） */
    private class Def(val id: Int, val register: String, val stmt: IR1Stmt?, val addr: Long)

    private val defs = ArrayList<Def>()
    private val entryDefIds = HashMap<String, Int>()

    /** 每处使用：语句 + 寄存器 + 到达该处的定义集合 */
    private class Use(
        val stmt: IR1Stmt,
        val register: String,
        val reaching: Set<Int>,
        val addr: Long,
        /** 同一条语句自己产生的定义点，用来认出 `reg = reg + 1` 这类自更新 */
        val ownDefIds: List<Int>,
        /** 语句文本上真写着这个寄存器名。为假时改名改不到它，这处使用不会露到输出里 */
        val fromText: Boolean
    )

    private val uses = ArrayList<Use>()

    // ---------------------------------------------------------------- 入口

    /**
     * 做分析。[applyRegisters] / [applyStackSlots] 决定改不改写对应那类存储位置的名字，
     * 都为 false 时只分析、只打日志。返回识别出的可拆分位置列表。
     */
    fun run(applyRegisters: Boolean, applyStackSlots: Boolean = applyRegisters): List<RegisterSplit> {
        val cfg = try {
            BlockCfg.build(method).also { if (debug) dumpCfg(it) }
        } catch (t: Throwable) {
            Logger.WARN("  register-split: CFG rebuild failed, skipped (${t.message})")
            return emptyList()
        }
        if (cfg.blocks.size > MAX_BLOCKS) {
            Logger.INFO("  register-split: ${cfg.blocks.size} blocks exceeds limit, skipped")
            return emptyList()
        }

        if (DEBUG) {
            Logger.INFO("  register-split CFG: root=0x${cfg.rootAddr.toString(16)} blocks=${cfg.blocks.size}")
            for (addr in cfg.order) {
                val outs = cfg.succ[addr]?.joinToString(",") { "0x${it.toString(16)}" } ?: ""
                val node = cfg.nodes[addr]
                Logger.INFO("    0x${addr.toString(16)} [${node?.javaClass?.simpleName}] -> $outs")
            }
        }

        collectDefs(cfg)
        // 有一条指令写了什么看不出来，到达定义就可能算错，算错就会把名字安到别的值上。
        // 宁缺勿错：整个方法退回不拆，日志写明是哪条指令，下一轮往指令表里补。
        blindSpot?.let {
            Logger.INFO("  register-split: unmodeled instruction $it, method left unsplit")
            return emptyList()
        }
        if (defs.size > MAX_DEFS) {
            Logger.INFO("  register-split: ${defs.size} definitions exceeds limit, skipped")
            return emptyList()
        }
        if (defs.isEmpty()) return emptyList()

        val inStates = solveReachingDefs(cfg)
        if (inStates == null) {
            Logger.WARN("  register-split: reaching definitions did not converge, skipped")
            return emptyList()
        }
        collectUses(cfg, inStates)

        if (DEBUG) {
            for (def in defs) {
                if (def.stmt == null) continue
                val kind = if (def.stmt is CallStmt) "[call-clobber] " else ""
                Logger.INFO("    def #${def.id} ${def.register} @0x${def.addr.toString(16)}: $kind${def.stmt.brief()}")
            }
            for (use in uses) {
                Logger.INFO("    use ${use.register} @0x${use.addr.toString(16)} reaching=${use.reaching} : ${use.stmt.brief()}")
            }
        }

        val splits = partition()
        if (splits.isEmpty()) return emptyList()

        val applied = splits.filter { if (isStackSlot(it.register)) applyStackSlots else applyRegisters }
        if (applied.isNotEmpty()) applyRenames(applied)
        return splits
    }

    // ---------------------------------------------------------------- 定义与使用

    /**
     * 块里的一条 IR1 语句，连同它的写入与读取。
     */
    private class Item(
        val addr: Long,
        val stmt: IR1Stmt,
        val writes: List<String>,
        val reads: List<String>,
        val textReads: Set<String>,
        val blind: String?
    ) {
        val defIds = ArrayList<Int>()
    }

    /** 块地址 → 该块按地址排好的语句表 */
    private val itemsByBlock = HashMap<Long, List<Item>>()

    private fun buildItems(block: Block): List<Item> {
        val items = ArrayList<Item>()
        for (stmt in block.getStmts()) {
            val effect = effectOf(stmt)
            items.add(Item(stmt.insn.addr, stmt, effect.writes, effect.reads, effect.textReads, effect.blind))
        }
        items.sortBy { it.addr }
        return items
    }

    /**
     * IR0 留下了指令、IR1 却没生成语句的那些写入（NIA_SPLIT_DEBUG=1 才打）。
     *
     * 这类指令都是 IR0 标了 removable 的：折进调用参数表的传参 mov、压缩指针的移位、
     * 线程寄存器的记账。**本分析不把它们算成定义**，理由是：
     *
     * 漏掉一次写入，只会让后面的读取多看到几个早就该被覆盖掉的定义，并查集把它们并到
     * 一起 —— 结果是版本更少，也就是少拆，不会多拆。少拆时那处读取沿用的名字，正是
     * 完全不拆时它本来就会用的那个名字，所以拆分没有让任何事情变坏；真要说错，错在 IR0
     * 把这条写入丢了，拆不拆都一样错。
     *
     * 反过来，如果把它们算成定义，就会出现"整个版本只由这类写入定义"的情形：
     * 没有任何一条语句能承载这个版本的新名字，输出里于是出现没人声明过的变量
     * （实测 retirement、stringarray 两个样本就是这么坏的）。所以这里只清点、不参与分析。
     */
    private fun reportHiddenWrites(cfg: BlockCfg) {
        var count = 0
        for (addr in cfg.order) {
            val block = cfg.blocks[addr]!!
            for (insn in block.insns) {
                if (block.getStmt(insn.addr) != null) continue
                val effect = machineEffect(insn)
                if (effect == null) {
                    Logger.INFO("    hidden-unknown 0x${insn.addr.toString(16)} ${insn.brief()}")
                    count++
                    continue
                }
                val writes = effect.writes.mapNotNull { topRegister(it) }
                if (writes.isEmpty()) continue
                Logger.INFO("    hidden-write 0x${insn.addr.toString(16)} ${writes.joinToString(",")} : ${insn.brief()}")
                count++
            }
        }
        if (count > 0) Logger.INFO("    hidden writes without IR1 statement: $count")
    }

    /** 第一条"写了什么看不出来"的指令；非空就整个方法不拆 */
    private var blindSpot: String? = null

    private fun dumpCfg(cfg: BlockCfg) {
        Logger.INFO("    cfg blocks: " + cfg.order.joinToString(", ") { "0x" + it.toString(16) })
        for (addr in cfg.order) {
            val node = cfg.nodes[addr]
            Logger.INFO("      0x${addr.toString(16)} [${node?.javaClass?.simpleName}] stmts=${cfg.blocks[addr]?.getStmts()?.asSequence()?.count()} -> " +
                (cfg.succ[addr]?.joinToString(",") { "0x" + it.toString(16) } ?: ""))
        }
        val all = method.getBlockNodes(true).map { it.value.addr }.toSet()
        val missing = all - cfg.order.toSet()
        Logger.INFO("    cfg missing blocks(${missing.size}): " + missing.sorted().joinToString(", ") { "0x" + it.toString(16) })
    }

    private fun collectDefs(cfg: BlockCfg) {
        val registers = LinkedHashSet<String>()
        for (addr in cfg.order) {
            val items = buildItems(cfg.blocks[addr]!!)
            itemsByBlock[addr] = items
            for (item in items) {
                item.blind?.let { if (blindSpot == null) blindSpot = it }
                registers.addAll(item.reads)
                registers.addAll(item.writes)
            }
        }
        if (blindSpot != null) return
        if (DEBUG) reportHiddenWrites(cfg)

        for (reg in registers) {
            val def = Def(defs.size, reg, null, Long.MIN_VALUE)
            defs.add(def)
            entryDefIds[reg] = def.id
        }
        for (addr in cfg.order) {
            for (item in itemsByBlock[addr]!!) {
                for (reg in item.writes) {
                    val def = Def(defs.size, reg, item.stmt, item.addr)
                    defs.add(def)
                    item.defIds.add(def.id)
                }
            }
        }
    }

    /**
     * 一条语句对寄存器/栈槽的写入与读取。
     *
     * [blind] 非空表示"这条指令写了什么看不出来"，理由写在里面。
     * 到达定义分析的前提是每一次写入都看得见：看不见的写入会让后面的读取
     * 误以为读到的是更早的那个定义，两个本不相干的值被并成一个变量，
     * 输出里的名字张冠李戴。所以碰到盲点就整个方法退回不拆。
     */
    private class StmtEffect(
        val writes: List<String>,
        val reads: List<String>,
        /** [reads] 里在语句文本上真写着寄存器名的那部分 —— 只有这些地方改名才改得到 */
        val textReads: Set<String> = emptySet(),
        val blind: String? = null
    )

    private val effects = HashMap<IR1Stmt, StmtEffect>()

    private fun effectOf(stmt: IR1Stmt): StmtEffect = effects.getOrPut(stmt) { computeEffect(stmt, stmt.insn) }

    /**
     * 这条语句（或没有语句、只有指令的那个位置）写了哪些寄存器、读了哪些。
     *
     * 写入有三种来源：
     * - `AssignStmt` 的左边是裸寄存器（`obj.f_8 = x` 里的 obj 是读取，不算定义）；
     * - `CallStmt` 把放返回值的那个寄存器写掉。调用之后再读它，读到的一定不是
     *   调用前的值。IR1 只把返回值记成 `ret_N`，没有把这次写入记成定义，
     *   于是"调用前的 0"和"调用返回的那个 double"被当成了同一个值
     *   （retirement 里 `int var24 = 0` 和 `double var24 = scanner.nextDouble()`
     *   同名就是这么来的）。这里按调用约定补上。
     * - 原始机器指令的语义。IR0 没提升成赋值的指令（`neg edi`）在 IR1 里只剩一行
     *   原文，写了 rdi 这件事一点痕迹都没有；`cdq` 写 rdx、`div` 写 rax 和 rdx
     *   这类隐式写入，就算指令被提升成了赋值也只记下了显式的那一半。
     *
     * 读取取两条线索的并集：语句文本里出现的寄存器名，加上机器指令的读操作数。
     * 后者补上文本看不到的那些 —— 内存操作数的基址、变址寄存器，以及 `setne al`
     * 这种只写低 8 位、高位留着的部分写入（部分写入等于先读后写）。
     * 读取取并集只会让更多定义汇合到一起，也就是只会少拆，不会拆错。
     *
     * 判据是调用约定与指令语义本身，不看被调用方是谁、返回什么类型 —— 返回类型在 IR1 里
     * 经常是空的（方法名查不到时就没填），靠它反而不可靠。
     */
    private fun computeEffect(stmt: IR1Stmt?, insn: IR0Insn): StmtEffect {
        // 赋值目标：左边是裸寄存器或栈槽才算写。
        // 左边是字段或数组元素时写的是内存，locationOf 会返回 null。
        val target = when {
            stmt is AssignStmt -> stmt.variable.toString().trim()
            insn is AssignInsn -> insn.variable.toString().trim()
            else -> null
        }
        val lhs = target?.let { locationOf(it) }

        val machine = machineEffect(insn) ?: return StmtEffect(
            emptyList(), emptyList(), emptySet(),
            "0x${insn.addr.toString(16)} `${rawInsn(insn)?.let { "${it.first} ${it.second}" } ?: insn.brief()}`"
        )

        val writes = LinkedHashSet<String>()
        lhs?.let { writes.add(it) }
        for (reg in machine.writes) topRegister(reg)?.let { writes.add(it) }

        val textReads = LinkedHashSet<String>()
        for (m in TOKEN.findAll(maskLiterals(readableText(stmt, insn, target, lhs)))) {
            locationOf(m.value)?.let { textReads.add(it) }
        }
        val reads = LinkedHashSet<String>(textReads)
        for (reg in machine.reads) topRegister(reg)?.let { reads.add(it) }

        return StmtEffect(writes.toList(), reads.toList(), textReads)
    }

    /**
     * 从这条语句/指令的文本里能读到寄存器的那一部分。
     *
     * 赋值的左边如果本身就是要写的那个寄存器，就不算读（`rdi = 0` 不是读 rdi）；
     * 左边是 `obj.f_8` 这种内存位置时要留着，里面的 obj 是读。
     */
    private fun readableText(stmt: IR1Stmt?, insn: IR0Insn, target: String?, lhs: String?): String {
        val lhsPart = if (target == null || lhs != null) "" else target
        return when {
            stmt is AssignStmt -> "$lhsPart ${stmt.value}"
            stmt != null -> stmt.brief()
            insn is AssignInsn -> "$lhsPart ${insn.value}"
            else -> insn.brief()
        }
    }

    /**
     * 原始机器指令的语义。返回 null 表示指令表里没有它 —— 看不清。
     *
     * IR0 自己合成的语句（`oriInsn` 为空的赋值、break/continue 之类）没有对应的机器指令，
     * 它们的效果就是 IR1 写的那样，返回一个空效果而不是盲点。
     */
    private fun machineEffect(insn: IR0Insn): InsnWriteEffects.Effect? = when (insn) {
        is CallInsn -> if (method.nativeApiCalls[insn.addr]?.resultBindings != null) NO_MACHINE_EFFECT
            else InsnWriteEffects.Effect(callerSaved, emptyList())
        // 纯控制流，一个寄存器都不写
        is JccInsn, is RetInsn, is BreakInsn, is ContinueInsn -> NO_MACHINE_EFFECT
        // 没提升成赋值的指令：IR1 里只剩一行原文，写了谁全靠指令表
        is BasicInsn -> InsnWriteEffects.of(insn.opcode, insn.opStr, arm64)
        // 提升过的也要问原指令：显式目的操作数 IR1 记下了，隐式写入没有
        //（`div` 写 rax 和 rdx，IR1 只留下 rax）。
        // IR0 自己合成、没有原始指令的语句，效果就是 IR1 写的那样。
        is AssignInsn, is CmpInsn, is IfInsn ->
            rawInsn(insn)?.let { InsnWriteEffects.of(it.first, it.second, arm64) } ?: NO_MACHINE_EFFECT
        // 没见过的指令种类：看不清，按盲点处理
        else -> null
    }

    /**
     * 这条 IR0 指令背后的机器指令：助记符与操作数串。
     *
     * `lock cmpxchg` 会被 IR0 记成 opcode 为 "cmp" 的 [CmpInsn]，可它其实写 rax 和
     * 目的操作数。所以一律问 `oriInsn`，不看 IR0 自己填的 opcode。
     */
    private fun rawInsn(insn: IR0Insn): Pair<String, String>? = when (insn) {
        is BasicInsn -> insn.opcode to insn.opStr
        is AssignInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
        is IfInsn -> insn.cmpInsn?.oriInsn?.let { it.mnemonic to it.opStr }
        is CmpInsn -> insn.oriInsn?.let { it.mnemonic to it.opStr }
        else -> null
    }

    /**
     * 调用一定会写掉的寄存器：放返回值的那两个。
     *
     * System V AMD64 的返回值在 rax（整数与引用）和 xmm0（浮点）；AArch64 在 x0。
     * 不看返回类型 —— `CallStmt.retValue.type` 在方法名查不到时是空的，靠它不可靠；
     * 就算被调用方返回 void，这两个寄存器也是它的临时用地，调用之后的值跟调用前无关。
     *
     * 传参用的 rdi/rsi/rdx/rcx/r8/r9 按调用约定同样是 caller-saved，但这里**不算**：
     * 编译器保存/恢复参数的那对存取在 IR 里常常被折没了，只剩一条 `rdi = rdi`。
     * 把它们也算成被写掉，参数的活跃区间就会在第一个调用处断开，
     * 代码生成靠裸寄存器名恢复参数名的那条路跟着失灵（`void testArray(int size)`
     * 会变成 `void testArray(int var26)`）。IR 说没变就当没变，属于"没有证据不拆"。
     */
    private val callerSaved: List<String> by lazy {
        if (arm64) listOf("x0") else listOf("rax", "xmm0")
    }

    private val arm64: Boolean by lazy {
        method.binaryFile is io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
    }


    /** 把字符串字面量里的内容遮掉, 免得字面量里的单词被当成寄存器 */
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

    private fun copyState(state: State): State {
        val copy = State()
        for ((k, v) in state) copy[k] = LinkedHashSet(v)
        return copy
    }

    private fun mergeInto(target: State, source: State) {
        for ((k, v) in source) target.getOrPut(k) { LinkedHashSet() }.addAll(v)
    }

    private fun transfer(blockAddr: Long, state: State) {
        for (item in itemsByBlock[blockAddr] ?: return) {
            for (defId in item.defIds) {
                state[defs[defId].register] = LinkedHashSet<Int>().apply { add(defId) }
            }
        }
    }

    /**
     * 到达定义：标准的迭代求解。
     *
     * 迭代次数封顶只是兜底；真到了上限说明没算到不动点，这时返回 null 让调用方整个放弃，
     * 而不是拿一份半成品接着往下拆 —— 半成品会少算到达定义，正好拆出错的版本。
     */
    private fun solveReachingDefs(cfg: BlockCfg): HashMap<Long, State>? {
        val inStates = HashMap<Long, State>()
        val outStates = HashMap<Long, State>()
        for (addr in cfg.order) {
            inStates[addr] = State()
            outStates[addr] = State()
        }
        val entryState = State()
        for ((reg, id) in entryDefIds) entryState[reg] = LinkedHashSet<Int>().apply { add(id) }

        var changed = true
        var rounds = 0
        while (changed && rounds < 200) {
            changed = false
            rounds++
            for (addr in cfg.order) {
                val newIn = if (addr == cfg.rootAddr) copyState(entryState) else State()
                for (p in cfg.pred[addr] ?: emptySet<Long>()) mergeInto(newIn, outStates[p]!!)
                val newOut = copyState(newIn)
                transfer(addr, newOut)
                if (newOut != outStates[addr]) {
                    outStates[addr] = newOut
                    changed = true
                }
                inStates[addr] = newIn
            }
        }
        if (changed) return null
        return inStates
    }

    private fun collectUses(cfg: BlockCfg, inStates: HashMap<Long, State>) {
        val native = NativeStaticInitialization.graph(method)
        val represented = defs.filter { it.stmt != null }.map { it.register to it.addr }.toSet()

        for (addr in cfg.order) {
            val state = copyState(inStates[addr]!!)
            for (item in itemsByBlock[addr]!!) {
                for (reg in item.reads) {
                    // An already lifted array read no longer depends on a
                    // removed machine reload. Do not merge its obsolete IR
                    // lifetime with a later scalar counter through this hidden use.
                    if (reg !in item.textReads && native != null && reg in X86_TOP) {

                        val reaching = state[reg].orEmpty().map { defs[it] }
                        val hasReference = reaching.any { def ->
                            val stmt = def.stmt as? AssignStmt
                            val value = stmt?.value as? io.vlinx.image.analyzer.ir1.variable.IVariable
                            value?.type?.endsWith("[]") == true ||
                                (stmt?.value as? io.vlinx.image.analyzer.ir0.variable.RetValue)?.let { ret ->
                                    ret.arrayDescriptor != null || method.nativeApiCalls[def.addr]?.let { call ->
                                        call.resultBindings != null && call.returnType.isNotBlank() &&
                                            call.returnType !in setOf("void", "boolean", "byte", "short", "char", "int", "long", "float", "double")
                                    } == true
                                } == true
                        }
                        val hasScalar = reaching.any { def ->
                            val instruction = native.instructions[def.addr]
                            instruction != null && NativeScalarEntry.width(instruction.args[0]) == 4 &&
                                instruction.op in setOf("inc", "dec", "add", "sub", "imul", "xor")
                        }
                        if (hasReference && hasScalar && NativeHiddenRegisterRead.replaced(native,item.addr,reg,
                            represented.filter { it.first == reg }.map { it.second }.toSet())) continue
                    }
                    val reaching = LinkedHashSet(state[reg] ?: emptySet<Int>())
                    if (reaching.isEmpty()) entryDefIds[reg]?.let { reaching.add(it) }
                    uses.add(
                        Use(item.stmt, reg, reaching, item.addr, item.defIds, item.textReads.contains(reg))
                    )
                }
                for (defId in item.defIds) {
                    state[defs[defId].register] = LinkedHashSet<Int>().apply { add(defId) }
                }
            }
        }
    }

    // ---------------------------------------------------------------- 版本划分

    private lateinit var parent: IntArray

    private fun find(x: Int): Int {
        var r = x
        while (parent[r] != r) r = parent[r]
        var c = x
        while (parent[c] != c) { val n = parent[c]; parent[c] = r; c = n }
        return r
    }

    private fun union(a: Int, b: Int) {
        val ra = find(a); val rb = find(b)
        if (ra != rb) parent[maxOf(ra, rb)] = minOf(ra, rb)
    }

    /** 每处使用把它的到达定义并成一个版本；`reg = reg + 1` 这类自更新连带并入 */
    private val debug = System.getenv("NIA_SPLIT_DEBUG") == "1"

    private fun loadsArrayReference(stmt: IR1Stmt): Boolean = stmt is AssignStmt &&
        (stmt.value as? io.vlinx.image.analyzer.ir1.variable.ArrayItem)?.type?.endsWith("[]") == true

    private fun partition(): List<RegisterSplit> {
        parent = IntArray(defs.size) { it }
        for (use in uses) {
            val ids = ArrayList(use.reaching)
            // `reg = reg + 1` 这类自更新: 新定义和它读到的旧定义是同一个活跃区间。
            // 调用对 caller-saved 寄存器的写入不算, 它跟调用前的值没关系。
            if (use.stmt !is CallStmt && !loadsArrayReference(use.stmt)) {
                use.ownDefIds.firstOrNull { defs[it].register == use.register }?.let { ids.add(it) }
            }
            for (i in 1 until ids.size) union(ids[0], ids[i])
        }

        val versionsByRoot = LinkedHashMap<Int, Version>()
        for (def in defs) {
            val root = find(def.id)
            val version = versionsByRoot.getOrPut(root) { Version(def.register, def.register) }
            if (def.stmt == null) version.fromEntry = true else version.defAddrs.add(def.addr)
        }
        for (use in uses) {
            val root = find(use.reaching.first())
            val version = versionsByRoot[root] ?: continue
            version.useAddrs.add(use.addr)
            if (use.fromText) version.textUses++
        }

        val byRegister = LinkedHashMap<String, MutableList<Version>>()
        for (version in versionsByRoot.values) {
            byRegister.getOrPut(version.register) { ArrayList() }.add(version)
        }

        val splits = ArrayList<RegisterSplit>()
        if (debug) for ((reg, all) in byRegister) {
            Logger.INFO("    versions $reg: " + all.joinToString(" | ") { v ->
                "defs=[${v.defAddrs.joinToString(",") { "0x" + it.toString(16) }}]" +
                    " uses=[${v.useAddrs.joinToString(",") { "0x" + it.toString(16) }}]" + (if (v.fromEntry) " entry" else "")
            })
        }
        for ((reg, all) in byRegister) {
            // 没有使用者的版本是死存储, 不参与拆分 —— 给它另起名字只会让死存储消除失效
            val live = all.filter { it.useAddrs.isNotEmpty() }
            if (live.size < 2) continue
            // 不比地址区间。版本分得对不对由到达定义保证: 两个定义被并到一起,
            // 当且仅当有某处使用同时能读到它们; 反过来两个版本分开, 就说明没有任何一处
            // 使用可能读到两者 —— 它们在程序里本来就是两个变量, 地址怎么交错都不影响。
            //
            // 这里曾有一道闸: 各版本地址区间交叠就整个寄存器不拆。它拦下的恰恰是最需要拆的
            // 情形(循环体的地址天然落在循环头和回边之间)。留它是因为代码生成靠文本猜变量身份,
            // 接不住更多的名字。2026-09-04 变量表就位、几处按名字猜的规则改成按数据流之后,
            // 去掉它: fibonacci2 的 nextTerm/firstTerm/secondTerm 轮换第一次完整地出来了。
            val sorted = live.sortedBy { it.rangeStart() }
            // 命名顺序：方法入口带进来的那个版本永远沿用原名，其余按地址先后排。
            // 入口版本装的就是调用约定送进来的参数，代码生成认参数靠的正是裸寄存器名
            // （"第一个整型参数在 rdi"），这个名字一改，参数名就恢复不出来了。
            // 死版本(没有使用者)也要参与命名，否则它沿用原名、最早的活版本也拿原名，
            // 两个撞在一起等于没拆。但基础名要给最早的**活**版本 ——
            // 死版本的语句照样会被输出，让它占着基础名，输出里就会出现一个
            // 没人声明过的裸寄存器名。
            val ordered = all.sortedWith(compareBy({ if (it.fromEntry) 0 else 1 }, { it.rangeStart() }))
            // 基础名给最早一个在文本上露过面的活版本。只被机器指令读到、语句文本里
            // 压根没有这个寄存器名的版本(IR0 已经把值算成常量了)在输出里看不见，
            // 让它占着基础名，只会把真正露面的那个挤成 _v2，白白换一个名字。
            val baseVersion = ordered.firstOrNull { it.textUses > 0 }
                ?: ordered.firstOrNull { it.useAddrs.isNotEmpty() }
                ?: ordered.first()
            var suffix = 2
            for (version in ordered) {
                version.name = when {
                    version === baseVersion -> reg
                    // 栈槽的新版本仍然叫 sp_N, 只是换一个没人用过的槽号。
                    // 代码生成里到处按 `sp_\d+` 认栈变量(还要把 sp_48 变成 var48),
                    // 名字保持这个形状, 那些地方就一行都不用改。
                    isStackSlot(reg) -> "sp_${nextFreeSlot()}"
                    else -> "$reg$VERSION_SUFFIX${suffix++}"
                }
            }
            splits.add(RegisterSplit(reg, sorted))
            splitRegisters.add(reg)
        }
        versionsByRootCache = versionsByRoot
        return splits
    }

    /**
     * 分一个没被用过的栈槽号。
     *
     * 起点取方法里出现过的最大槽号往上留一段，步长 8（栈槽按 8 字节对齐），
     * 保证不会跟真实的槽号撞上。
     */
    private fun nextFreeSlot(): Int {
        if (slotCursor == 0) slotCursor = maxUsedSlot() + 1024
        slotCursor += 8
        return slotCursor
    }

    private var slotCursor = 0

    private fun maxUsedSlot(): Int {
        var max = 0
        for (def in defs) {
            val m = SLOT_NUMBER.find(def.register) ?: continue
            val n = m.groupValues[1].toIntOrNull() ?: continue
            if (n > max) max = n
        }
        for (use in uses) {
            val m = SLOT_NUMBER.find(use.register) ?: continue
            val n = m.groupValues[1].toIntOrNull() ?: continue
            if (n > max) max = n
        }
        return max
    }

    private val splitRegisters = LinkedHashSet<String>()
    private var versionsByRootCache: Map<Int, Version> = emptyMap()

    // ---------------------------------------------------------------- 改写

    private fun applyRenames(splits: List<RegisterSplit>) {
        val perStmt = HashMap<IR1Stmt, HashMap<String, String>>()
        val arrayLoadTargets = HashMap<IR1Stmt, String>()
        // 同一条语句上同一个寄存器被要求两个名字, 说明分析自相矛盾。
        // 这时整个寄存器都不改 —— 只跳过这一条会让同一个值在别处叫两个名字, 更糟。
        val conflicted = LinkedHashSet<String>()

        fun record(stmt: IR1Stmt, register: String, name: String) {
            if (name == register) return
            val map = perStmt.getOrPut(stmt) { HashMap() }
            val existing = map[register]
            if (existing != null && existing != name) {
                conflicted.add(register)
                return
            }
            map[register] = name
        }

        for (def in defs) {
            val stmt = def.stmt ?: continue
            if (!splitRegisters.contains(def.register)) continue
            // 调用对返回值寄存器的定义在语句文本里没有对应的写法(只有 ret_N)，
            // 没有可改的地方；名字由后面读它的语句带出来。
            // 但代码生成合成返回值声明时要知道这个名字，记到 Method 上供它查。
            if (stmt is CallStmt) {
                val callVersion = versionsByRootCache[find(def.id)] ?: continue
                if (callVersion.name != def.register) {
                    method.splitReturnRegisterNames[stmt.insn.addr] = callVersion.name
                }
                method.splitReturnRegisterNameSet.getOrPut(stmt.insn.addr) { LinkedHashSet() }.add(callVersion.name)
                continue
            }
            val version = versionsByRootCache[find(def.id)] ?: continue
            // `index = rows[index]` overwrites an integer with an array reference.
            // The address reads the old version; the destination defines a new one.
            if (loadsArrayReference(stmt) && (stmt as AssignStmt).variable.toString() == def.register) {
                arrayLoadTargets[stmt] = version.name
                perStmt.getOrPut(stmt) { HashMap() }
                continue
            }
            record(stmt, def.register, version.name)
        }
        for (use in uses) {
            if (!splitRegisters.contains(use.register)) continue
            val version = versionsByRootCache[find(use.reaching.first())] ?: continue
            record(use.stmt, use.register, version.name)
        }

        if (conflicted.isNotEmpty()) {
            Logger.WARN("  register-split: inconsistent versions on ${conflicted.joinToString(",")}, left unsplit")
        }
        arrayLoadTargets.entries.removeIf { baseRegister(it.value) in conflicted }

        for ((stmt, map) in perStmt) {
            conflicted.forEach { map.remove(it) }
            if (map.isEmpty() && stmt !in arrayLoadTargets) continue
            method.splitRegisterNames[stmt.insn.addr] = map.toMap()
            rewriteStmt(stmt, map)
            arrayLoadTargets[stmt]?.let { target ->
                stmt as AssignStmt
                stmt.variable = UnresolvedVariable(stmt.variable.type, target)
            }
        }
    }

    /**
     * 把语句里的寄存器名换成版本名。
     *
     * 各类语句最终都以文本形式进入代码生成（`brief()` / `toString()`），
     * 所以统一按词边界做文本替换，再写回语句持有的字段。
     */
    private fun rewriteStmt(stmt: IR1Stmt, map: Map<String, String>) {
        when (stmt) {
            is AssignStmt -> {
                val lhs = stmt.variable.toString()
                val newLhs = rename(lhs, map)
                if (newLhs != lhs) {
                    val replacement = UnresolvedVariable(stmt.variable.type, newLhs)
                    replacement.removable = stmt.variable.removable
                    stmt.variable = replacement
                }
                val value = stmt.value
                if (value != null) {
                    val text = value.toString()
                    val newText = rename(text, map)
                    if (newText != text) stmt.value = newText
                }
            }

            is IfStmt -> {
                val text = stmt.condition.toString()
                val newText = rename(text, map)
                if (newText != text) {
                    stmt.condition.items.clear()
                    stmt.condition.items.add(newText)
                }
            }

            is CallStmt -> {
                val text = stmt.brief()
                val newText = rename(text, map)
                if (newText != text) stmt.rewriteBrief(newText)
                // 实参表是代码生成读实参的另一条路(sboutlining 的拼接表达式走的就是它)。
                // 只改 brief 的话，那条路读到的还是旧名字，输出里就留下一个没人声明过的
                // 变量(retirement 的 "You can retire in " + var33 就是这么来的)。
                for (i in stmt.arguments.indices) {
                    val arg = stmt.arguments[i]?.toString() ?: continue
                    val renamed = rename(arg, map)
                    if (renamed != arg) stmt.arguments[i] = renamed
                }
            }

            is UnresolvedStmt -> {
                val text = stmt.brief()
                val newText = rename(text, map)
                if (newText != text) stmt.rewriteBrief(newText)
            }

            else -> {}
        }
    }

    private fun rename(text: String, map: Map<String, String>): String {
        if (text.isEmpty()) return text
        if (!text.contains('"')) return renameSegment(text, map)
        // 字符串字面量原样保留
        val out = StringBuilder()
        var i = 0
        while (i < text.length) {
            val quote = text.indexOf('"', i)
            if (quote < 0) { out.append(renameSegment(text.substring(i), map)); break }
            out.append(renameSegment(text.substring(i, quote), map))
            val end = text.indexOf('"', quote + 1)
            if (end < 0) { out.append(text.substring(quote)); break }
            out.append(text, quote, end + 1)
            i = end + 1
        }
        return out.toString()
    }

    private fun renameSegment(text: String, map: Map<String, String>): String {
        return TOKEN.replace(text) { m ->
            val location = locationOf(m.value)
            if (location == null) m.value else map[location] ?: m.value
        }
    }

    /** 供日志使用的一行描述 */
    fun describe(split: RegisterSplit): String {
        return split.versions.joinToString(", ") { v ->
            val start = if (v.rangeStart() == Long.MAX_VALUE) "-" else "0x${v.rangeStart().toString(16)}"
            val end = if (v.rangeEnd() == Long.MIN_VALUE) "-" else "0x${v.rangeEnd().toString(16)}"
            "${v.name}[$start..$end] defs=${v.defAddrs.size} uses=${v.useAddrs.size}"
        }
    }
}
