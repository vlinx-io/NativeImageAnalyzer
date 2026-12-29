package io.vlinx.image.analyzer.ir1.analysis

/**
 * 一条机器指令写了哪些寄存器、读了哪些寄存器。
 *
 * 到达定义分析的前提是"每一次写入都看得见"。看不见的写入会让它后面的读取
 * 误以为自己读到的是更早的那个定义，两个本不相干的值于是被并成同一个变量，
 * 输出里的名字就张冠李戴 —— 这比少还原一句话危险得多。
 *
 * 所以这里只认表里明确列出的指令。表里没有的一律返回 null，表示"看不清"，
 * 由调用方把整个方法退回不拆。
 *
 * 判据全部来自指令语义本身（x86-64 / AArch64 手册），不看方法名、字面量或样本长相。
 */
object InsnWriteEffects {

    /** Only for native operands, not identifiers in generated Java. */
    fun registerOf(operand: String, arm64: Boolean = false): String? {
        val key = operand.trim().lowercase()
        if (arm64) {
            return when (key) {
                "sp", "wsp" -> "sp"
                "fp" -> "x29"
                "lr" -> "x30"
                "xzr", "wzr" -> null
                else -> {
                    val dot = key.indexOf('.')
                    val base = if (dot > 1 && key[0] == 'v') key.substring(0, dot) else key
                    ASM_REG[base]
                }
            }
        }
        return ASM_REG[key]
    }

    /** [writes] 这条指令写掉的寄存器（64 位视图名），[reads] 它读到的寄存器 */
    class Effect(val writes: List<String>, val reads: List<String>)

    // ------------------------------------------------------------ 寄存器名

    /**
     * 汇编操作数里的寄存器名 → 64 位视图。
     *
     * 这张表收全了各种宽度（含 al/ah/dx/sil 这类），因为它只用来解析真正的汇编操作数，
     * 不像 IR1 语句文本那样会有"dx 其实是个普通单词"的误判风险。
     */
    private val ASM_REG: Map<String, String> = HashMap<String, String>().apply {
        val named = listOf("ax" to "rax", "bx" to "rbx", "cx" to "rcx", "dx" to "rdx")
        for ((short, top) in named) {
            val letter = short[0]
            put(top, top)
            put("e$short", top)
            put(short, top)
            put("${letter}l", top)
            put("${letter}h", top)
        }
        for (short in listOf("si", "di", "bp", "sp")) {
            val top = "r$short"
            put(top, top)
            put("e$short", top)
            put(short, top)
            put("${short}l", top)
        }
        for (i in 8..15) {
            val top = "r$i"
            put(top, top)
            put("${top}d", top)
            put("${top}w", top)
            put("${top}b", top)
        }
        for (i in 0..31) {
            put("xmm$i", "xmm$i")
            put("ymm$i", "xmm$i")
            put("zmm$i", "xmm$i")
        }
        // AArch64: wN 是 xN 的 32 位视图, vN/dN/sN/qN/hN/bN 是同一个 SIMD 寄存器的不同视图
        for (i in 0..30) {
            put("x$i", "x$i")
            put("w$i", "x$i")
        }
        for (i in 0..31) {
            put("v$i", "v$i")
            put("q$i", "v$i")
            put("d$i", "v$i")
            put("s$i", "v$i")
            put("h$i", "v$i")
            put("b$i", "v$i")
        }
    }

    /** 宽度不足 32 位的写入只改低几位，高位是留着的，因此这种写入同时也是一次读取 */
    private val PARTIAL_WIDTH: Set<String> = HashSet<String>().apply {
        for (letter in listOf("a", "b", "c", "d")) {
            add("${letter}x"); add("${letter}l"); add("${letter}h")
        }
        for (short in listOf("si", "di", "bp", "sp")) { add(short); add("${short}l") }
        for (i in 8..15) { add("r${i}w"); add("r${i}b") }
        // AArch64 的 w 视图写入会把高 32 位清零, 不算部分写入; 32 位以下的 SIMD 视图算
        for (i in 0..31) { add("h$i"); add("b$i") }
    }

    private val IDENT = Regex("[A-Za-z_][A-Za-z0-9_]*")

    // ------------------------------------------------------------ x86-64 指令表

    /** 只动标志位、内存或控制流，一个寄存器都不写 */
    private val X86_NO_WRITE: Set<String> = setOf(
        "cmp", "test", "ptest", "vptest",
        "ucomisd", "ucomiss", "comisd", "comiss",
        "vucomisd", "vucomiss", "vcomisd", "vcomiss",
        "push", "pushfq", "nop", "int3", "hlt", "ud2", "ud1", "int1",
        "prefetchnta", "prefetcht0", "prefetcht1", "prefetcht2", "prefetchw",
        "lfence", "mfence", "sfence", "pause", "vzeroupper", "vzeroall",
        "endbr64", "endbr32", "cld", "std", "clc", "stc", "cmc",
        "jmp", "ret", "retf", "bt", "data16", "wait", "fwait",
        // 跳转: Capstone 给的助记符
        "ja", "jae", "jb", "jbe", "jc", "jcxz", "je", "jecxz", "jrcxz",
        "jg", "jge", "jl", "jle", "jna", "jnae", "jnb", "jnbe", "jnc",
        "jne", "jng", "jnge", "jnl", "jnle", "jno", "jnp", "jns", "jnz",
        "jo", "jp", "jpe", "jpo", "js", "jz"
    )

    /** 目的操作数就是第一个操作数：它是寄存器就写它，是内存就只写内存 */
    private val X86_WRITE_OP0: Set<String> = setOf(
        "mov", "movabs", "movzx", "movsx", "movsxd", "movbe",
        "movd", "movq", "movss", "movsd", "movaps", "movapd",
        "movdqa", "movdqu", "movups", "movupd", "movntdq", "movnti", "movntps", "movntpd",
        "movhps", "movlps", "movhpd", "movlpd", "movmskps", "movmskpd", "pmovmskb",
        "lea", "add", "sub", "and", "or", "xor", "adc", "sbb",
        "neg", "not", "inc", "dec",
        "shl", "shr", "sal", "sar", "rol", "ror", "rcl", "rcr",
        "shlx", "shrx", "sarx", "rorx",
        "bsf", "bsr", "bswap", "popcnt", "lzcnt", "tzcnt",
        "bts", "btr", "btc", "bextr", "blsi", "blsr", "blsmsk", "andn", "bzhi", "pdep", "pext",
        "cvtsi2sd", "cvtsi2ss", "cvtsd2ss", "cvtss2sd",
        "cvttsd2si", "cvttss2si", "cvtsd2si", "cvtss2si",
        "cvtdq2pd", "cvtdq2ps", "cvtpd2ps", "cvtps2pd", "cvttpd2dq", "cvttps2dq",
        "cvtpd2dq", "cvtps2dq",
        "sqrtsd", "sqrtss", "sqrtpd", "sqrtps", "rsqrtss", "rcpss",
        "addsd", "addss", "addpd", "addps", "subsd", "subss", "subpd", "subps",
        "mulsd", "mulss", "mulpd", "mulps", "divsd", "divss", "divpd", "divps",
        "maxsd", "maxss", "maxpd", "maxps", "minsd", "minss", "minpd", "minps",
        "andpd", "andps", "andnpd", "andnps", "orpd", "orps", "xorpd", "xorps",
        "pxor", "por", "pand", "pandn", "paddb", "paddw", "paddd", "paddq",
        "psubb", "psubw", "psubd", "psubq", "pmulld", "pmullw", "pmuludq",
        "pslld", "psllq", "psllw", "psrld", "psrlq", "psrlw", "psrad", "psraw",
        "pslldq", "psrldq", "pcmpeqb", "pcmpeqw", "pcmpeqd", "pcmpeqq",
        "pcmpgtb", "pcmpgtw", "pcmpgtd", "pcmpgtq",
        "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq",
        "punpckhbw", "punpckhwd", "punpckhdq", "punpckhqdq",
        "unpcklpd", "unpcklps", "unpckhpd", "unpckhps",
        "shufpd", "shufps", "pshufd", "pshufb", "pshuflw", "pshufhw",
        "packuswb", "packsswb", "packssdw", "palignr", "pblendw", "pblendvb",
        "pinsrb", "pinsrw", "pinsrd", "pinsrq", "pextrb", "pextrw", "pextrd", "pextrq",
        "roundsd", "roundss", "roundpd", "roundps", "blendvpd", "blendvps",
        "pop", "popfq",
    ) + listOf("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false", "neq_oq", "ge", "gt", "true")
        .flatMap { p -> listOf("sd", "ss", "pd", "ps").map { t -> "cmp$p$t" } }.toSet() + setOf(
        "adcx", "adox", "crc32", "rdrand", "rdseed",
        // setcc / cmovcc 在下面按前缀识别, 这里不列
    )

    /** 条件码后缀，用来认出 setcc / cmovcc 这两族 */
    private val CONDITIONS = listOf(
        "a", "ae", "b", "be", "c", "e", "g", "ge", "l", "le", "na", "nae", "nb", "nbe",
        "nc", "ne", "ng", "nge", "nl", "nle", "no", "np", "ns", "nz", "o", "p", "pe", "po", "s", "z"
    )

    private val X86_SETCC: Set<String> = CONDITIONS.map { "set$it" }.toSet()
    private val X86_CMOVCC: Set<String> = CONDITIONS.map { "cmov$it" }.toSet()

    private val CALLER_SAVED_RETURN = listOf("rax", "xmm0")

    // ------------------------------------------------------------ 入口

    /**
     * 求一条指令的写入效果。返回 null 表示表里没有这条指令 —— 调用方应当整个方法放弃拆分。
     *
     * [mnemonic] 与 [opStr] 直接来自反汇编器；[arm64] 决定查哪张表。
     */
    fun of(mnemonic: String?, opStr: String?, arm64: Boolean): Effect? {
        val raw = mnemonic?.trim()?.lowercase() ?: return null
        if (raw.isEmpty()) return null
        val ops = splitOperands(opStr)
        return if (arm64) aarch64(raw, ops) else x86(raw, ops)
    }

    // ------------------------------------------------------------ x86-64

    private fun x86(rawMnemonic: String, rawOps: List<String>): Effect? {
        var m = rawMnemonic
        val ops = rawOps

        // 前缀: lock 只影响原子性, 不影响写谁
        if (m.startsWith("lock ")) m = m.removePrefix("lock ").trim()

        // REP adds the count register. The operation itself determines which
        // pointer(s) it uses: STOS never reads or writes RSI, LODS never RDI.
        if (m.startsWith("rep ") || m.startsWith("repe ") || m.startsWith("repz ") ||
            m.startsWith("repne ") || m.startsWith("repnz ")
        ) {
            val body = m.substringAfter(' ').trim()
            val stringOp = stringOpEffect(body) ?: return null
            return Effect(
                (stringOp.writes + "rcx").distinct(),
                (stringOp.reads + "rcx").distinct()
            )
        }

        stringOpEffect(m)?.let { return it }

        if (X86_NO_WRITE.contains(m)) return Effect(emptyList(), readsOfAll(ops))

        // 调用: 按调用约定, 返回值寄存器一定被写掉。
        // 传参寄存器同样是 caller-saved, 但这里跟 RegisterLiveRangeSplitter 保持一致不算 ——
        // 编译器保存/恢复参数的那对存取常常在 IR 里就没了, 算上会把参数的活跃区间切断。
        if (m == "call" || m == "callq") {
            return Effect(CALLER_SAVED_RETURN, readsOfAll(ops))
        }

        if (X86_SETCC.contains(m) || X86_CMOVCC.contains(m) || X86_WRITE_OP0.contains(m)) {
            return writeOp0(ops)
        }

        // AVX 的三操作数形式与对应的 SSE 指令写同一个地方, 只是不破坏源操作数
        if (m.startsWith("v") && X86_WRITE_OP0.contains(m.substring(1))) return writeOp0(ops)

        when (m) {
            "cdq", "cwd", "cqo" -> return Effect(listOf("rdx"), listOf("rax"))
            "cdqe", "cwde", "cbw" -> return Effect(listOf("rax"), listOf("rax"))
            "leave" -> return Effect(listOf("rbp", "rsp"), listOf("rbp"))
            "cpuid" -> return Effect(listOf("rax", "rbx", "rcx", "rdx"), listOf("rax", "rcx"))
            "rdtsc" -> return Effect(listOf("rax", "rdx"), emptyList())
            "rdtscp" -> return Effect(listOf("rax", "rcx", "rdx"), emptyList())
            "xgetbv" -> return Effect(listOf("rax", "rdx"), listOf("rcx"))
            "syscall" -> return Effect(listOf("rax", "rcx", "r11"), emptyList())

            // 单操作数形式的乘除法隐式用 rdx:rax; imul 还有二/三操作数形式
            "div", "idiv" -> return Effect(
                listOf("rax", "rdx"), (listOf("rax", "rdx") + readsOfAll(ops)).distinct()
            )

            "mul", "imul" -> return if (ops.size <= 1) {
                Effect(listOf("rax", "rdx"), (listOf("rax") + readsOfAll(ops)).distinct())
            } else {
                writeOp0(ops)
            }

            // 两个操作数互换: 两边都写, 两边都读
            "xchg", "xadd" -> {
                val writes = ops.mapNotNull { regOperand(it)?.name }
                return Effect(writes, readsOfAll(ops))
            }

            // cmpxchg dst, src: 相等就把 src 写进 dst, 否则把 dst 写进 rax
            "cmpxchg" -> {
                val writes = ArrayList<String>()
                regOperand(ops.getOrNull(0) ?: "")?.let { writes.add(it.name) }
                writes.add("rax")
                return Effect(writes.distinct(), (readsOfAll(ops) + "rax").distinct())
            }

            "cmpxchg8b", "cmpxchg16b" -> return Effect(
                listOf("rax", "rdx"), (listOf("rax", "rbx", "rcx", "rdx") + readsOfAll(ops)).distinct()
            )

            "shld", "shrd" -> return writeOp0(ops)
        }

        return null
    }

    /**
     * 串操作指令 movs/stos/lods/scas。
     *
     * 这几条按后缀带宽度(movsb/movsq…)，不带后缀的 `movsd` 与 SSE 的 movsd 撞名，
     * 靠"有没有操作数"分不开，所以只认带宽度后缀且不是 SSE 写法的形式。
     */
    private fun stringOpEffect(m: String): Effect? = when (m) {
        "movsb", "movsw", "movsq" -> Effect(listOf("rsi", "rdi"), listOf("rsi", "rdi"))
        "stosb", "stosw", "stosd", "stosq" -> Effect(listOf("rdi"), listOf("rax", "rdi"))
        "lodsb", "lodsw", "lodsd", "lodsq" -> Effect(listOf("rax", "rsi"), listOf("rsi"))
        "scasb", "scasw", "scasd", "scasq" -> Effect(listOf("rdi"), listOf("rax", "rdi"))
        "cmpsb", "cmpsw", "cmpsq" -> Effect(listOf("rsi", "rdi"), listOf("rsi", "rdi"))
        else -> null
    }

    // ------------------------------------------------------------ AArch64

    /** 只读、只写内存或只改控制流 */
    private val ARM_NO_WRITE: Set<String> = setOf(
        "cmp", "cmn", "tst", "ccmp", "ccmn",
        "b", "br", "ret", "nop", "hint", "yield", "wfe", "wfi", "sev", "sevl",
        "cbz", "cbnz", "tbz", "tbnz", "brk", "hlt", "udf", "svc", "hvc", "smc",
        "dmb", "dsb", "isb", "prfm", "prfum", "clrex",
        "paciasp", "autiasp", "pacibsp", "autibsp", "bti",
        "str", "strb", "strh", "stur", "sturb", "sturh", "stp", "stnp",
        "stlr", "stlrb", "stlrh", "stllr"
    )

    /** 目的寄存器是第一个操作数 */
    private val ARM_WRITE_OP0: Set<String> = setOf(
        "mov", "movz", "movn", "mvn", "movi", "fmov",
        "add", "adds", "sub", "subs", "neg", "negs", "adc", "sbc", "adrp", "adr",
        "mul", "madd", "msub", "mneg", "smull", "umull", "smaddl", "umaddl",
        "smsubl", "umsubl", "smnegl", "umnegl", "smulh", "umulh", "sdiv", "udiv",
        "and", "ands", "orr", "orn", "eor", "eon", "bic", "bics",
        "lsl", "lsr", "asr", "ror", "lslv", "lsrv", "asrv", "rorv",
        "sxtb", "sxth", "sxtw", "uxtb", "uxth", "uxtw",
        "ubfx", "sbfx", "ubfiz", "sbfiz", "ubfm", "sbfm", "extr",
        "clz", "cls", "rbit", "rev", "rev16", "rev32", "rev64",
        "csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv", "cneg",
        "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw",
        "ldur", "ldurb", "ldurh", "ldursb", "ldursh", "ldursw",
        "ldar", "ldarb", "ldarh", "ldaxr", "ldxr", "ldaxrb", "ldaxrh", "ldxrb", "ldxrh",
        "stxr", "stlxr", "stxrb", "stlxrb", "stxrh", "stlxrh",
        "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt", "fmadd", "fmsub", "fnmadd", "fnmsub",
        "fcvt", "fcvtzs", "fcvtzu", "fcvtms", "fcvtps", "fcvtas", "fcvtns",
        "scvtf", "ucvtf", "frinta", "frintm", "frintn", "frintp", "frintz",
        "fcsel", "fmax", "fmin", "fmaxnm", "fminnm",
        "dup", "ins", "umov", "smov", "not", "cnt", "addv", "uaddlv"
    )

    /** 既读又写第一个操作数 */
    private val ARM_RMW_OP0: Set<String> = setOf(
        "movk", "bfi", "bfxil",
        "cas", "casa", "casl", "casal",
        "casb", "casab", "caslb", "casalb",
        "cash", "casah", "caslh", "casalh"
    )

    /** 原子操作：写第二个操作数（返回旧值） */
    private val ARM_WRITE_OP1: Set<String> = setOf(
        "ldadd", "ldadda", "ldaddl", "ldaddal",
        "ldaddb", "ldaddab", "ldaddlb", "ldaddalb",
        "ldaddh", "ldaddah", "ldaddlh", "ldaddalh",
        "swp", "swpa", "swpl", "swpal"
    )

    /** 前两个操作数都是目的寄存器 */
    private val ARM_WRITE_OP0_OP1: Set<String> = setOf("ldp", "ldnp", "ldpsw", "ldxp", "ldaxp")

    /** 浮点比较只写标志位 */
    private val ARM_FCMP: Set<String> = setOf("fcmp", "fcmpe", "fccmp", "fccmpe")

    private fun aarch64(m: String, ops: List<String>): Effect? {
        if (ARM_NO_WRITE.contains(m) || ARM_FCMP.contains(m)) {
            val writes = writebackReg(ops)
            return Effect(writes, readsOfAll(ops, arm64 = true))
        }
        if (m.startsWith("b.") || m == "bl" || m == "blr") {
            // 调用: 返回值在 x0 / v0
            return if (m == "bl" || m == "blr") Effect(listOf("x0", "v0"), readsOfAll(ops, arm64 = true))
            else Effect(emptyList(), readsOfAll(ops, arm64 = true))
        }
        if (ARM_RMW_OP0.contains(m)) {
            val dst = ops.firstOrNull() ?: return null
            val reg = regOperand(dst, arm64 = true)
            val writes = listOfNotNull(reg?.name)
            return Effect(writes, readsOfAll(ops, arm64 = true))
        }
        if (ARM_WRITE_OP1.contains(m)) {
            val dst = ops.getOrNull(1) ?: return null
            val reg = regOperand(dst, arm64 = true)
            val writes = listOfNotNull(reg?.name)
            val reads = (readsOf(ops.firstOrNull().orEmpty(), arm64 = true) + readsOfAll(ops.drop(2), arm64 = true)).distinct()
            return Effect(writes, reads)
        }
        if (ARM_WRITE_OP0.contains(m)) {
            val base = writeOp0(ops, arm64 = true) ?: return null
            val wb = writebackReg(ops)
            return if (wb.isEmpty()) base else Effect((base.writes + wb).distinct(), base.reads)
        }
        if (ARM_WRITE_OP0_OP1.contains(m)) {
            val writes = ArrayList<String>()
            val partialReads = ArrayList<String>()
            for (i in 0..1) {
                val op = regOperand(ops.getOrNull(i) ?: "", arm64 = true) ?: continue
                writes.add(op.name)
                if (op.partial) partialReads.add(op.name)
            }
            writes.addAll(writebackReg(ops))
            return Effect(writes.distinct(), (partialReads + readsOfAll(ops.drop(2), arm64 = true)).distinct())
        }
        return null
    }

    /** Pre-index `[base, #off]!` or post-index `[base], #off` modifies the base register. */
    private fun writebackReg(ops: List<String>): List<String> {
        for (i in ops.indices) {
            val raw = ops[i].trim()
            val isPre = raw.startsWith("[") && raw.endsWith("]!")
            val isPost = raw.startsWith("[") && raw.endsWith("]") && i + 1 < ops.size && ops[i + 1].trim().startsWith("#")
            if (isPre || isPost) {
                val inner = raw.substring(1, raw.indexOf(']')).substringBefore(',').trim()
                val reg = registerOf(inner, arm64 = true)
                if (reg != null) return listOf(reg)
            }
        }
        return emptyList()
    }

    // ------------------------------------------------------------ 操作数

    private class RegOperand(val name: String, val partial: Boolean)

    /**
     * 目的操作数是第一个：它是寄存器就写它；是内存(`[...]`)就只写内存，
     * 里面出现的寄存器全部按读取算。
     */
    private fun writeOp0(ops: List<String>, arm64: Boolean = false): Effect? {
        // 这几族指令一定有目的操作数; 一个都没有说明反汇编给的形式跟表里想的不是一回事,
        // 这时候宁可报"看不清", 不要当成"什么都没写"。
        val dst = ops.firstOrNull() ?: return null
        val reg = regOperand(dst, arm64)
        val reads = readsOfAll(ops.drop(1), arm64).toMutableList()
        if (reg == null) {
            // 目的是内存: 地址里的寄存器是读
            reads.addAll(readsOf(dst, arm64))
            return Effect(emptyList(), reads.distinct())
        }
        // 宽度不足 32 位的写入保留高位, 等于读一遍再写回去
        if (reg.partial) reads.add(reg.name)
        return Effect(listOf(reg.name), reads.distinct())
    }

    /** 操作数整体就是一个寄存器时返回它，否则返回 null（内存、立即数、标号、移位表达式） */
    private fun regOperand(op: String, arm64: Boolean = false): RegOperand? {
        val text = op.trim().lowercase()
        if (text.isEmpty() || text.contains('[')) return null
        val top = registerOf(text, arm64) ?: return null
        val partial = if (arm64) (text.length >= 2 && (text[0] == 'h' || text[0] == 'b') && text[1].isDigit())
        else PARTIAL_WIDTH.contains(text)
        return RegOperand(top, partial)
    }

    private fun readsOfAll(ops: List<String>, arm64: Boolean = false): List<String> {
        val out = LinkedHashSet<String>()
        for (op in ops) out.addAll(readsOf(op, arm64))
        return out.toList()
    }

    /** 一个操作数里读到的所有寄存器（内存操作数的基址、变址都算读） */
    private fun readsOf(op: String, arm64: Boolean = false): List<String> {
        val out = LinkedHashSet<String>()
        for (m in IDENT.findAll(op.lowercase())) {
            registerOf(m.value, arm64)?.let { out.add(it) }
        }
        return out.toList()
    }

    /**
     * 把操作数串切开。
     *
     * Intel 语法里方括号内不会有逗号，AArch64 的 `[x0, #8]` 和 `{v0.16b}` 会有，
     * 所以按括号深度切，不是简单 split。
     */
    private fun splitOperands(opStr: String?): List<String> {
        val text = opStr?.trim() ?: return emptyList()
        if (text.isEmpty()) return emptyList()
        val out = ArrayList<String>()
        val sb = StringBuilder()
        var depth = 0
        for (c in text) {
            when (c) {
                '[', '{', '(' -> { depth++; sb.append(c) }
                ']', '}', ')' -> { depth--; sb.append(c) }
                ',' -> if (depth == 0) { out.add(sb.toString().trim()); sb.setLength(0) } else sb.append(c)
                else -> sb.append(c)
            }
        }
        if (sb.isNotBlank()) out.add(sb.toString().trim())
        return out
    }
}
