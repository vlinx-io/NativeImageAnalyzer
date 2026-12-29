package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/** 一条指令的效果。读取以 Expr.Read 表示，SSA 重命名时解析。 */
sealed interface Effect {
    data class Write(val loc: Loc, val value: Expr) : Effect
    data class Store(val address: Expr, val value: Expr, val width: Int) : Effect
    /** 调用：clobbers 中的位置在调用后变成调用结果或不可用 */
    data class Call(val site: CallSite, val clobbers: Set<Loc>) : Effect
    data class Branch(val cond: Expr, val target: Long) : Effect
    data class Jump(val target: Long) : Effect
    data object Return : Effect
    /** 不会返回：抛异常的运行时入口、int3/ud2 */
    data object Terminate : Effect
    /** 有副作用的内在操作(如 rep stos 批量写)；writes 中的位置之后不可用 */
    data class Intrinsic(val name: String, val args: List<Expr>, val writes: Set<Loc>) : Effect
    data class Unsupported(val reason: String) : Effect
    /** 只有 SSA 能证明值为零时才支持这条指令的窄化语义。 */
    data class RequireZero(val value: Expr, val reason: String) : Effect
}

/**
 * x86-64 指令语义(Intel 语法，capstone 输出)。
 *
 * 宽度规则按硬件：32 位写入把寄存器高 32 位清零；8/16 位写入只改低位，
 * 用 Insert 表示与旧值合并。只读的 r14(堆基址)、r15(线程)、rsp(帧)
 * 视为方法入口值；帧的建立与撤销(调整 rsp)不产生效果。
 */
object X86Semantics : IsaSemantics {
    override val abi: TargetAbi = TargetAbi.LINUX_AMD64
    private val GPR = listOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp") + (8..15).map { "r$it" }
    private val GPR_TABLE: Map<String, Pair<String, Int>> = buildMap {
        for (base in GPR) {
            put(base, base to 8)
            if (base[1].isDigit()) {
                put(base + "d", base to 4)
                put(base + "w", base to 2)
                put(base + "b", base to 1)
            } else {
                val core = base.drop(1)
                put("e$core", base to 4)
                put(core, base to 2)
                val low = if (core.endsWith("x")) core.dropLast(1) + "l" else core + "l"
                put(low, base to 1)
            }
        }
    }
    private val XMM_TABLE: Map<String, String> = buildMap {
        for (i in 0..31) {
            put("xmm$i", "xmm$i")
            put("ymm$i", "xmm$i")
        }
    }
    private val CMP_FP_RE = Regex("cmp(eq|lt|le|unord|neq|nlt|nle|ord)(sd|ss)")

    /** 通用寄存器操作数 → (64 位基础名, 字节宽度)。ah/bh/ch/dh 这种高字节不支持。 */
    fun gpr(text: String): Pair<String, Int>? = GPR_TABLE[text.trim()]

    fun xmm(text: String): String? = XMM_TABLE[text.trim()]

    /** Java 调用可以覆写的位置：除 rsp、r14、r15 以外的全部通用寄存器与 xmm，另加标志位。 */
    val CALL_CLOBBERS: Set<Loc> = (GPR.filter { it != "rsp" && it != "r14" && it != "r15" } + (0..15).map { "xmm$it" })
        .map { Loc.Reg(it) }.toSet() + Loc.Flags

    private fun read(reg: String, width: Int): Expr {
        val full = Expr.Read(Loc.Reg(reg), 8)
        return if (width == 8) full else Expr.Trunc(full, width)
    }

    /** 寄存器写入：按宽度规则变成对 64 位位置的整体写入 */
    private fun writeReg(reg: String, width: Int, value: Expr): Effect = when (width) {
        8 -> Effect.Write(Loc.Reg(reg), value)
        4 -> Effect.Write(Loc.Reg(reg), Expr.Ext(value, false, 8))
        else -> Effect.Write(Loc.Reg(reg), Expr.Insert(Expr.Read(Loc.Reg(reg), 8), value, 8))
    }

    class Insn(val address: Long, val size: Int, val mnemonic: String, val operands: String) {
        val args: List<String> = if (operands.isBlank()) emptyList() else splitOperands(operands)
        val next get() = address + size
    }

    private fun splitOperands(text: String): List<String> {
        val out = ArrayList<String>(); var depth = 0; val cur = StringBuilder()
        for (c in text) {
            if (c == '[') depth++; if (c == ']') depth--
            if (c == ',' && depth == 0) { out.add(cur.toString().trim()); cur.clear() } else cur.append(c)
        }
        if (cur.isNotBlank()) out.add(cur.toString().trim())
        return out
    }

    /** 内存操作数的地址表达式；rsp 基址且无变址时返回栈槽 */
    sealed interface Mem {
        data class Stack(val offset: Long, val bytes: Int) : Mem
        data class Heap(val address: Expr, val bytes: Int) : Mem
    }

    private val ABS_MEM = Regex("""^(byte|word|dword|qword)\s+ptr\s+\[(0x[0-9a-fA-F]+|\d+)]$""")

    fun memory(insn: Insn, text: String): Mem? {
        val m = NativeValueFlow.memory(text) ?: run {
            val abs = ABS_MEM.matchEntire(text.trim()) ?: return null
            val bytes = when (abs.groupValues[1]) { "byte" -> 1; "word" -> 2; "dword" -> 4; "qword" -> 8; else -> return null }
            val off = NativeValueFlow.number(abs.groupValues[2])?.takeIf { it in 0L until 0x1000L } ?: return null
            return Mem.Heap(Expr.Const(off, 8), bytes)
        }
        if (m.base == "rsp" && m.index == null) return Mem.Stack(m.offset, m.bytes)
        var address: Expr = if (m.base == "rip") Expr.Const(insn.next + m.offset, 8)
            else Expr.Binary(BinOp.ADD, read(m.base, 8), Expr.Const(m.offset, 8), 8)
        if (m.base == "rip") return Mem.Heap(address, m.bytes)
        if (m.index != null) {
            val idx: Expr = read(m.index, 8)
            val scaled = if (m.scale == 1) idx else Expr.Binary(BinOp.MUL, idx, Expr.Const(m.scale.toLong(), 8), 8)
            address = Expr.Binary(BinOp.ADD, address, scaled, 8)
        }
        return Mem.Heap(address, m.bytes)
    }

    /** 操作数读取：寄存器、立即数、内存。defaultWidth 用于立即数。 */
    private fun operand(insn: Insn, text: String, defaultWidth: Int): Expr? {
        gpr(text)?.let { (reg, w) -> return read(reg, w) }
        xmm(text)?.let { return Expr.Read(Loc.Reg(it), 16) }
        NativeValueFlow.number(text)?.let { v ->
            // 立即数按目标宽度解释：imm32 在 64 位运算里符号扩展
            val value = when (defaultWidth) { 4 -> v.toInt().toLong(); 2 -> v.toShort().toLong(); 1 -> v.toByte().toLong(); else -> v }
            return Expr.Const(value, defaultWidth)
        }
        return when (val m = memory(insn, text) ?: return null) {
            is Mem.Stack -> Expr.Read(Loc.Slot(m.offset), m.bytes)
            is Mem.Heap -> Expr.Load(m.address, m.bytes)
        }
    }

    private fun width(insn: Insn, text: String): Int? =
        gpr(text)?.second ?: xmm(text)?.let { 16 } ?: NativeValueFlow.memory(text)?.bytes?.takeIf { it > 0 }

    /** 写入一个操作数(寄存器、栈槽、内存) */
    private fun write(insn: Insn, text: String, value: Expr): List<Effect> {
        gpr(text)?.let { (reg, w) -> return listOf(writeReg(reg, w, value)) }
        xmm(text)?.let { return listOf(Effect.Write(Loc.Reg(it), value)) }
        return when (val m = memory(insn, text) ?: return listOf(Effect.Unsupported("operand $text"))) {
            is Mem.Stack -> listOf(Effect.Write(Loc.Slot(m.offset), value))
            is Mem.Heap -> listOf(Effect.Store(m.address, value, m.bytes))
        }
    }

    private val BIN = mapOf("add" to BinOp.ADD, "sub" to BinOp.SUB, "and" to BinOp.AND, "or" to BinOp.OR, "xor" to BinOp.XOR,
        "shl" to BinOp.SHL, "sal" to BinOp.SHL, "shr" to BinOp.SHR, "sar" to BinOp.SAR)

    override fun effects(insn: Insn, callTarget: (Long) -> Boolean, terminating: Boolean): List<Effect> {
        val op = insn.mnemonic.lowercase()
        val a = insn.args
        fun unsupported() = listOf(Effect.Unsupported("${insn.mnemonic} ${insn.operands}"))
        special(insn, op, a)?.let { return it }
        when {
            op == "nop" || op.startsWith("prefetch") || op == "endbr64" || op == "pause" -> return emptyList()
            op == "xchg" && a.size == 2 && a[0] == a[1] -> return emptyList()
            op == "int3" || op == "ud2" || op == "hlt" -> return listOf(Effect.Terminate)
            op == "ret" -> return listOf(Effect.Return)
            op == "jmp" -> return NativeValueFlow.number(a[0])?.let { listOf(Effect.Jump(it)) } ?: unsupported()
            op.startsWith("j") -> {
                val cc = Cc.of(op.drop(1)) ?: return unsupported()
                val target = NativeValueFlow.number(a[0]) ?: return unsupported()
                return listOf(Effect.Branch(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), target))
            }
            op == "call" -> {
                val target = NativeValueFlow.number(a[0])
                val site = CallSite(insn.address, target, if (target == null) operand(insn, a[0], 8) else null)
                return if (terminating) listOf(Effect.Call(site, CALL_CLOBBERS), Effect.Terminate)
                    else listOf(Effect.Call(site, CALL_CLOBBERS))
            }
        }
        // 帧的建立与撤销
        if (a.isNotEmpty() && gpr(a[0])?.first == "rsp" && op in setOf("mov", "add", "sub", "lea")) return emptyList()

        when (op) {
            "mov", "movabs" -> {
                val w = width(insn, a[0]) ?: width(insn, a[1]) ?: return unsupported()
                val v = operand(insn, a[1], w) ?: return unsupported()
                return write(insn, a[0], v)
            }
            "movzx", "movsx", "movsxd" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                val sw = width(insn, a[1]) ?: return unsupported()
                val v = operand(insn, a[1], sw) ?: return unsupported()
                return write(insn, a[0], if (sw == w) v else Expr.Ext(v, op != "movzx", w))
            }
            "lea" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                val m = memory(insn, a[1]) ?: return unsupported()
                val addr = when (m) {
                    is Mem.Stack -> Expr.Binary(BinOp.ADD, read("rsp", 8), Expr.Const(m.offset, 8), 8)
                    is Mem.Heap -> m.address
                }
                return write(insn, a[0], if (w == 8) addr else Expr.Trunc(addr, w))
            }
            "add", "sub", "and", "or", "xor", "shl", "sal", "shr", "sar" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                if (op == "xor" && a[0] == a[1]) return write(insn, a[0], Expr.Const(0, w)) + Effect.Write(Loc.Flags,
                    Expr.Flags(FlagKind.RESULT, Expr.Const(0, w), Expr.Const(0, w), w))
                val x = operand(insn, a[0], w) ?: return unsupported()
                val count = if (op in setOf("shl", "sal", "shr", "sar")) (if (a.size == 1) Expr.Const(1, w) else operand(insn, a[1], 1)?.let {
                    if (it.width == w) it else if (it is Expr.Const) Expr.Const(it.value, w) else Expr.Ext(it, false, w) }) else operand(insn, a[1], w)
                val y = count ?: return unsupported()
                val r = Expr.Binary(BIN.getValue(op), x, y, w)
                val flags = when (op) {
                    "sub" -> Expr.Flags(FlagKind.CMP, x, y, w)
                    "and", "or", "xor" -> Expr.Flags(FlagKind.RESULT, r, Expr.Const(0, w), w)
                    else -> Expr.Flags(FlagKind.RESULT, r, Expr.Const(0, w), w)
                }
                return write(insn, a[0], r) + Effect.Write(Loc.Flags, flags)
            }
            "shlx", "shrx", "sarx" -> {
                if (a.size != 3) return unsupported()
                val w = gpr(a[0])?.second ?: return unsupported()
                if (w !in setOf(4, 8)) return unsupported()
                val x = operand(insn, a[1], w) ?: return unsupported()
                val y = operand(insn, a[2], w) ?: return unsupported()
                val binOp = when (op) {
                    "shlx" -> BinOp.SHL
                    "shrx" -> BinOp.SHR
                    else -> BinOp.SAR
                }
                // BMI2 shift instructions do not modify any arithmetic flags.
                return write(insn, a[0], Expr.Binary(binOp, x, y, w))
            }
            "rorx" -> {
                if (a.size != 3) return unsupported()
                val w = gpr(a[0])?.second ?: return unsupported()
                if (w !in setOf(4, 8)) return unsupported()
                val x = operand(insn, a[1], w) ?: return unsupported()
                val raw = operand(insn, a[2], 1) ?: return unsupported()
                val count = if (raw.width == w) raw else if (raw is Expr.Const) Expr.Const(raw.value, w) else Expr.Ext(raw, false, w)
                val mask = Expr.Const((w * 8 - 1).toLong(), w)
                val n = Expr.Binary(BinOp.AND, count, mask, w)
                val complement = Expr.Binary(BinOp.AND, Expr.Binary(BinOp.SUB, Expr.Const(0, w), n, w), mask, w)
                val left = Expr.Binary(BinOp.SHL, x, complement, w)
                val right = Expr.Binary(BinOp.SHR, x, n, w)
                // BMI2 rorx does not modify any arithmetic flags.
                return write(insn, a[0], Expr.Binary(BinOp.OR, left, right, w))
            }
            "lzcnt" -> {
                if (a.size != 2) return unsupported()
                val w = gpr(a[0])?.second ?: return unsupported()
                if (w !in setOf(4, 8) || width(insn, a[1]) != w) return unsupported()
                val x = operand(insn, a[1], w) ?: return unsupported()
                // LZCNT is defined for zero, unlike BSR. Its CF/ZF do not have
                // arithmetic-result semantics; keep flag consumers unsupported.
                return write(insn, a[0], Expr.Unary(UnOp.CLZ, x, w)) + clobberFlags()
            }
            "rol", "ror" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                if (w != 4 && w != 8) return unsupported()
                val x = operand(insn, a[0], w) ?: return unsupported()
                val raw = if (a.size == 1) Expr.Const(1, w) else operand(insn, a[1], 1) ?: return unsupported()
                val count = if (raw.width == w) raw else Expr.Ext(raw, false, w)
                val mask = Expr.Const((w * 8 - 1).toLong(), w)
                val n = Expr.Binary(BinOp.AND, count, mask, w)
                val complement = Expr.Binary(BinOp.AND, Expr.Binary(BinOp.SUB, Expr.Const(0, w), n, w), mask, w)
                val left = Expr.Binary(BinOp.SHL, x, if (op == "rol") n else complement, w)
                val right = Expr.Binary(BinOp.SHR, x, if (op == "rol") complement else n, w)
                // CF/OF differ from shift flags; reject consumers until modeled.
                return write(insn, a[0], Expr.Binary(BinOp.OR, left, right, w)) + clobberFlags()
            }
            "inc", "dec" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                val x = operand(insn, a[0], w) ?: return unsupported()
                val r = Expr.Binary(if (op == "inc") BinOp.ADD else BinOp.SUB, x, Expr.Const(1, w), w)
                // dec 的标志与 cmp x,1 相同；inc 的 ZF/SF 取自结果
                val flags = if (op == "dec") Expr.Flags(FlagKind.CMP, x, Expr.Const(1, w), w) else Expr.Flags(FlagKind.RESULT, r, Expr.Const(0, w), w)
                return write(insn, a[0], r) + Effect.Write(Loc.Flags, flags)
            }
            "andn" -> {
                if (a.size != 3) return unsupported()
                val w = gpr(a[0])?.second ?: return unsupported()
                if (w !in setOf(4, 8) || gpr(a[1])?.second != w) return unsupported()
                val x = operand(insn, a[1], w) ?: return unsupported()
                val y = operand(insn, a[2], w) ?: return unsupported()
                if (y.width != w) return unsupported()
                val result = Expr.Binary(BinOp.AND, Expr.Unary(UnOp.NOT, x, w), y, w)
                // PF/AF are undefined, unlike ordinary AND. Reject flag users
                // until the individual BMI flag semantics are represented.
                return write(insn, a[0], result) + clobberFlags()
            }
            "blsi", "blsr" -> {
                if (a.size != 2) return unsupported()
                val w = gpr(a[0])?.second ?: return unsupported()
                if (w != 4 && w != 8) return unsupported()
                val x = operand(insn, a[1], w) ?: return unsupported()
                val mask = if (op == "blsi") Expr.Unary(UnOp.NEG, x, w)
                    else Expr.Binary(BinOp.SUB, x, Expr.Const(1, w), w)
                val isolated = Expr.Binary(BinOp.AND, x, mask, w)
                // BMI flags are not the flags of an ordinary AND; do not reuse them.
                return write(insn, a[0], isolated) + clobberFlags()
            }
            "neg", "not" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                val x = operand(insn, a[0], w) ?: return unsupported()
                val r = Expr.Unary(if (op == "neg") UnOp.NEG else UnOp.NOT, x, w)
                return write(insn, a[0], r) + (if (op == "neg") listOf(Effect.Write(Loc.Flags, Expr.Flags(FlagKind.CMP, Expr.Const(0, w), x, w))) else emptyList())
            }
            "cmp", "test" -> {
                val w = width(insn, a[0]) ?: width(insn, a[1]) ?: return unsupported()
                val x = operand(insn, a[0], w) ?: return unsupported()
                val y = operand(insn, a[1], w) ?: return unsupported()
                return listOf(Effect.Write(Loc.Flags, Expr.Flags(if (op == "cmp") FlagKind.CMP else FlagKind.TEST, x, y, w)))
            }
            "imul" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                return when (a.size) {
                    2 -> { val x = operand(insn, a[0], w) ?: return unsupported(); val y = operand(insn, a[1], w) ?: return unsupported()
                        write(insn, a[0], Expr.Binary(BinOp.MUL, x, y, w)) + clobberFlags() }
                    3 -> { val x = operand(insn, a[1], w) ?: return unsupported(); val y = operand(insn, a[2], w) ?: return unsupported()
                        write(insn, a[0], Expr.Binary(BinOp.MUL, x, y, w)) + clobberFlags() }
                    1 -> {
                        val y = operand(insn, a[0], w) ?: return unsupported()
                        if (w != 4 && w != 8) return unsupported()
                        val x = read("rax", w)
                        listOf(writeReg("rax", w, Expr.Binary(BinOp.MUL, x, y, w)), writeReg("rdx", w, Expr.Binary(BinOp.MULHS, x, y, w))) + clobberFlags()
                    }
                    else -> unsupported()
                }
            }
            "mul" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                if (w != 4 && w != 8) return unsupported()
                val y = operand(insn, a[0], w) ?: return unsupported(); val x = read("rax", w)
                return listOf(writeReg("rax", w, Expr.Binary(BinOp.MUL, x, y, w)), writeReg("rdx", w, Expr.Binary(BinOp.MULHU, x, y, w))) + clobberFlags()
            }
            "div" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                if (w != 4 && w != 8) return unsupported()
                val y = operand(insn, a[0], w) ?: return unsupported()
                val x = read("rax", w)
                // 硬件被除数是 rdx:rax。高半部为零才等价于 Java 的单宽无符号除法；
                // 不可证明时整体回退，不能丢掉高半部或商溢出异常。
                return listOf(Effect.RequireZero(read("rdx", w), "unsigned division with nonzero or unknown high dividend"),
                    writeReg("rax", w, Expr.Binary(BinOp.UDIV, x, y, w)),
                    writeReg("rdx", w, Expr.Binary(BinOp.UREM, x, y, w))) + clobberFlags()
            }
            "idiv" -> {
                val w = width(insn, a[0]) ?: return unsupported()
                if (w != 4 && w != 8) return unsupported()
                // 被除数是 rdx:rax。只在 rdx 为 rax 的符号扩展(cdq/cqo)时建模，由 SSA 之后检查
                val y = operand(insn, a[0], w) ?: return unsupported(); val x = read("rax", w)
                return listOf(writeReg("rax", w, Expr.Binary(BinOp.SDIV, x, y, w)), writeReg("rdx", w, Expr.Binary(BinOp.SREM, x, y, w))) + clobberFlags()
            }
            "cdq" -> return listOf(writeReg("rdx", 4, Expr.Binary(BinOp.SAR, read("rax", 4), Expr.Const(31, 4), 4)))
            "cqo" -> return listOf(writeReg("rdx", 8, Expr.Binary(BinOp.SAR, read("rax", 8), Expr.Const(63, 8), 8)))
            "cdqe" -> return listOf(writeReg("rax", 8, Expr.Ext(read("rax", 4), true, 8)))
            "cwde" -> return listOf(writeReg("rax", 4, Expr.Ext(read("rax", 2), true, 4)))
        }
        if (op.startsWith("set")) {
            val cc = Cc.of(op.drop(3)) ?: return unsupported()
            return write(insn, a[0], Expr.BoolToInt(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), 1))
        }
        if (op.startsWith("cmov")) {
            val cc = Cc.of(op.drop(4)) ?: return unsupported()
            val w = width(insn, a[0]) ?: return unsupported()
            val x = operand(insn, a[0], w) ?: return unsupported(); val y = operand(insn, a[1], w) ?: return unsupported()
            return write(insn, a[0], Expr.Select(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), y, x, w))
        }
        return floating(insn, op, a) ?: unsupported()
    }

    private fun clobberFlags(): Effect = Effect.Write(Loc.Flags, Expr.Unknown("flags", 0))

    /** 原子操作、内存屏障、批量写、向量搬运 */
    private fun special(insn: Insn, op: String, a: List<String>): List<Effect>? {
        when {
            // push/pop：SVM 方法体内栈指针固定，push 与紧随的 pop 成对出现，用于在两个位置间搬 8 字节。
            // push X 先按原栈指针读 X，再写到 rsp-8(记作 -8 号栈槽)；pop Y 读 -8 号栈槽，
            // 栈指针加回之后才计算 Y 的地址，所以 Y 仍按原栈指针编号
            op == "push" && a.size == 1 -> {
                val v = operand(insn, a[0], 8) ?: return null
                if (v.width != 8) return null
                return listOf(Effect.Write(Loc.Slot(-8), v))
            }
            op == "pop" && a.size == 1 -> {
                if (width(insn, a[0]) != 8) return null
                return write(insn, a[0], Expr.Read(Loc.Slot(-8), 8))
            }
            // lock add [rsp], 0 是内存屏障(StoreLoad)，不改变任何值
            op == "lock add" && a.size == 2 && memory(insn, a[0]) is Mem.Stack && NativeValueFlow.number(a[1]) == 0L ->
                return listOf(clobberFlags())
            op == "lock cmpxchg" && a.size == 2 -> {
                val m = memory(insn, a[0]) as? Mem.Heap ?: return null
                val w = m.bytes
                val old = Expr.Load(m.address, w)
                val expected = read("rax", w)
                val value = operand(insn, a[1], w) ?: return null
                val flags = Expr.Flags(FlagKind.CMP, expected, old, w)
                val equal = Expr.Cond(Cc.E, flags)
                // 相等则写入新值，否则 rax 取回内存里的旧值
                return listOf(Effect.Store(m.address, Expr.Select(equal, value, old, w), w),
                    writeReg("rax", w, Expr.Select(equal, expected, old, w)), Effect.Write(Loc.Flags, flags))
            }
            op == "lock xadd" && a.size == 2 -> {
                val m = memory(insn, a[0]) as? Mem.Heap ?: return null
                val w = m.bytes
                val reg = gpr(a[1]) ?: return null
                val old = Expr.Load(m.address, w)
                val sum = Expr.Binary(BinOp.ADD, old, read(reg.first, w), w)
                return listOf(Effect.Store(m.address, sum, w), writeReg(reg.first, w, old),
                    Effect.Write(Loc.Flags, Expr.Flags(FlagKind.RESULT, sum, Expr.Const(0, w), w)))
            }
            op.startsWith("rep stos") -> {
                val w = when (op.last()) { 'b' -> 1; 'w' -> 2; 'd' -> 4; else -> 8 }
                return listOf(Effect.Intrinsic("fill", listOf(read("rdi", 8), read("rax", w), read("rcx", 8), Expr.Const(w.toLong(), 4)),
                    setOf(Loc.Reg("rdi"), Loc.Reg("rcx"))))
            }
            op in setOf("pcmpeqd", "vpcmpeqd") -> {
                // 整数向量与自身逐 lane 比较必为全 1；不同来源的比较不能当作常量。
                val vex = op.startsWith("v")
                if (a.size != (if (vex) 3 else 2)) return null
                val lhs = a[if (vex) 1 else 0]
                if (lhs != a.last() || xmm(lhs) == null) return null
                val dst = xmm(a[0]) ?: return null
                val w = if (a[0].startsWith("ymm")) 32 else 16
                if (lhs.startsWith("ymm") != (w == 32) || !vex && w != 16) return null
                return listOf(Effect.Write(Loc.Reg(dst), Expr.Const(-1, w)))
            }
            op in setOf("vmovdqu", "vmovdqa", "movdqu", "movdqa", "vmovups", "vmovaps", "vmovupd", "vmovapd") && a.size == 2 -> {
                val w = if (a.any { it.startsWith("ymm") || it.startsWith("ymmword") }) 32 else 16
                val dst = xmm(a[0]); val src = xmm(a[1])
                if (dst != null && src != null) return listOf(Effect.Write(Loc.Reg(dst), Expr.Read(Loc.Reg(src), w)))
                if (dst != null) {
                    val v = when (val m = memory(insn, a[1]) ?: return null) {
                        is Mem.Heap -> Expr.Load(m.address, w)
                        is Mem.Stack -> Expr.Read(Loc.Slot(m.offset), w)
                    }
                    return listOf(Effect.Write(Loc.Reg(dst), v))
                }
                if (src != null) {
                    val value = Expr.Read(Loc.Reg(src), w)
                    return when (val m = memory(insn, a[0]) ?: return null) {
                        is Mem.Heap -> listOf(Effect.Store(m.address, value, w))
                        is Mem.Stack -> listOf(Effect.Write(Loc.Slot(m.offset), value))
                    }
                }
                return null
            }
        }
        return null
    }

    /** SSE/AVX 标量浮点。xmm 位置按 16 字节整体建模，低位的 float/double 用 Trunc 取出 */
    private fun floating(insn: Insn, op0: String, a: List<String>): List<Effect>? {
        val op = if (op0.startsWith("v") && op0 != "vzeroupper") op0.drop(1) else op0
        if (op0 == "vzeroupper") return emptyList()
        // VEX 三操作数：dst, src1, src2 → dst = src1 op src2
        val three = op0.startsWith("v") && a.size == 3
        fun fwidth(): Int? = when {
            op.endsWith("sd") -> 8; op.endsWith("ss") -> 4; else -> null
        }
        fun src(text: String, w: Int): Expr? = xmm(text)?.let { Expr.Trunc(Expr.Read(Loc.Reg(it), 16), w) } ?: operand(insn, text, w)
        fun writeX(text: String, value: Expr, w: Int): List<Effect>? {
            val x = xmm(text) ?: return if (w == 8 || w == 4) write(insn, text, value) else null
            return listOf(Effect.Write(Loc.Reg(x), Expr.Insert(Expr.Read(Loc.Reg(x), 16), value, 16)))
        }
        // cmp<谓词>sd/ss：谓词成立时结果全 1，否则全 0
        CMP_FP_RE.matchEntire(op)?.let { m ->
            val w = if (m.groupValues[2] == "sd") 8 else 4
            val lhs = if (three) a[1] else a[0]; val rhs = a.last()
            return writeX(a[0], Expr.Float("cmp" + m.groupValues[1], listOf(src(lhs, w) ?: return null, src(rhs, w) ?: return null), w), w)
        }
        when (op) {
            "movsd", "movss" -> {
                val w = fwidth()!!
                if (three) return null
                val v = src(a[1], w) ?: return null
                // 从内存装载会清零高位；寄存器间只改低位。两者对标量运算没有区别
                return writeX(a[0], v, w)
            }
            "movq", "movd" -> {
                val w = if (op == "movq") 8 else 4
                val v = xmm(a[1])?.let { Expr.Trunc(Expr.Read(Loc.Reg(it), 16), w) } ?: operand(insn, a[1], w) ?: return null
                return xmm(a[0])?.let { listOf(Effect.Write(Loc.Reg(it), Expr.Ext(v, false, 16))) } ?: write(insn, a[0], v)
            }
            "movaps", "movapd", "movups", "movupd", "movdqa", "movdqu" -> {
                val x = xmm(a[0]); val y = xmm(a[1])
                if (x != null && y != null) return listOf(Effect.Write(Loc.Reg(x), Expr.Read(Loc.Reg(y), 16)))
                return null
            }
            "xorps", "xorpd", "pxor" -> {
                val vw = if (a.firstOrNull()?.startsWith("ymm") == true) 32 else 16
                if (a.size >= 2 && a[a.size - 1] == a[a.size - 2]) return listOf(Effect.Write(Loc.Reg(xmm(a[0]) ?: return null), Expr.Const(0, vw)))
                if (op == "pxor") return null
                // 与常量掩码异或(取负)
                val w = if (op.endsWith("pd")) 8 else 4
                val lhs = if (three) a[1] else a[0]; val rhs = a.last()
                return writeX(a[0], Expr.Float("xor", listOf(src(lhs, w) ?: return null, src(rhs, w) ?: return null), w), w)
            }
            "addsd", "subsd", "mulsd", "divsd", "addss", "subss", "mulss", "divss", "minsd", "maxsd", "sqrtsd", "sqrtss" -> {
                val w = fwidth()!!
                val kind = op.dropLast(2)
                val lhs = if (three) a[1] else a[0]; val rhs = a.last()
                val args = if (kind == "sqrt") listOf(src(rhs, w) ?: return null) else listOf(src(lhs, w) ?: return null, src(rhs, w) ?: return null)
                return writeX(a[0], Expr.Float(kind, args, w), w)
            }
            // 以下只建模低位那一路标量，结果记成 Float(种类)，由输出层按求值核验还原成 Math 函数
            "blendvpd", "blendvps" -> {
                val w = if (op.endsWith("pd")) 8 else 4
                // VEX: dst, src1, src2, mask；SSE: dst(=src1), src2，掩码隐含为 xmm0
                val (s1, s2, m) = if (a.size == 4) Triple(a[1], a[2], a[3]) else if (a.size == 2) Triple(a[0], a[1], "xmm0") else return null
                return writeX(a[0], Expr.Float("blendv", listOf(src(s1, w) ?: return null, src(s2, w) ?: return null, src(m, w) ?: return null), w), w)
            }
            "roundsd", "roundss" -> {
                val w = fwidth()!!
                val (source, imm) = if (a.size == 4) a[2] to a[3] else if (a.size == 3) a[1] to a[2] else return null
                val mode = NativeValueFlow.number(imm) ?: return null
                return writeX(a[0], Expr.Float("round${mode and 3}", listOf(src(source, w) ?: return null), w), w)
            }
            "andpd", "andps", "andnpd", "andnps", "orpd", "orps" -> {
                val w = if (op.endsWith("pd")) 8 else 4
                val lhs = if (three) a[1] else a[0]; val rhs = a.last()
                val kind = op.dropLast(2)
                return writeX(a[0], Expr.Float(kind, listOf(src(lhs, w) ?: return null, src(rhs, w) ?: return null), w), w)
            }
            "ucomisd", "comisd", "ucomiss", "comiss" -> {
                val w = if (op.endsWith("sd")) 8 else 4
                return listOf(Effect.Write(Loc.Flags, Expr.Flags(FlagKind.FCMP, src(a[0], w) ?: return null, src(a[1], w) ?: return null, w)))
            }
            "cvtsi2sd", "cvtsi2ss" -> {
                val w = if (op.endsWith("sd")) 8 else 4
                val iw = width(insn, a.last()) ?: return null
                return writeX(a[0], Expr.Float("i2f", listOf(operand(insn, a.last(), iw) ?: return null), w), w)
            }
            "cvttsd2si", "cvttss2si" -> {
                val fw = if (op.contains("sd")) 8 else 4
                val iw = width(insn, a[0]) ?: return null
                return write(insn, a[0], Expr.Float("f2i", listOf(src(a[1], fw) ?: return null), iw))
            }
            "cvtss2sd", "cvtsd2ss" -> {
                val (fw, tw) = if (op == "cvtss2sd") 4 to 8 else 8 to 4
                return writeX(a[0], Expr.Float("f2f", listOf(src(a.last(), fw) ?: return null), tw), tw)
            }
        }
        return null
    }
}
