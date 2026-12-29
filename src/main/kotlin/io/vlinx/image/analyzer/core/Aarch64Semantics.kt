package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/**
 * AArch64 (ARM64) instruction semantics for Capstone disassembly.
 *
 * Hardware width rules:
 * - Writing a 32-bit `wN` register zero-extends to 64-bit `xN`.
 * - `wzr`/`xzr` always read as 0 and discard writes.
 * - `x27` (heap base), `x28` (thread/TLAB), `sp` (stack frame), `x29` (fp), `x18` (Darwin reserved)
 *   are preserved across Java calls.
 * - Frame setup/teardown (`mov sp, xN`, `add/sub sp, sp, #imm`, `stp/ldp x29, x30, [sp, ...]`)
 *   produce no SSA effects.
 */
object Aarch64Semantics : IsaSemantics {
    override val abi: TargetAbi = TargetAbi.DARWIN_AARCH64

    private val GPR_TABLE: Map<String, Pair<String, Int>> = buildMap {
        for (i in 0..30) {
            put("x$i", "x$i" to 8)
            put("w$i", "x$i" to 4)
        }
        put("fp", "x29" to 8)
        put("lr", "x30" to 8)
        put("sp", "sp" to 8)
        put("wsp", "sp" to 4)
    }

    private val FP_TABLE: Map<String, Pair<String, Int>> = buildMap {
        for (i in 0..31) {
            put("v$i", "v$i" to 16)
            put("q$i", "v$i" to 16)
            put("d$i", "v$i" to 8)
            put("s$i", "v$i" to 4)
            put("h$i", "v$i" to 2)
            put("b$i", "v$i" to 1)
        }
    }

    /** Java calls may clobber all allocatable registers + link register + flags. */
    val CALL_CLOBBERS: Set<Loc> =
        ((0..30).filter { it !in setOf(18, 27, 28, 29) }.map { Loc.Reg("x$it") } +
            (0..31).map { Loc.Reg("v$it") }).toSet() + Loc.Flags

    fun gpr(text: String): Pair<String, Int>? = GPR_TABLE[text.trim().lowercase()]

    fun fp(text: String): Pair<String, Int>? {
        val raw = text.trim().lowercase()
        FP_TABLE[raw]?.let { return it }
        // Vector lane notation like v0.16b / v0.2d / v0.4s
        val dot = raw.indexOf('.')
        if (dot > 1 && raw[0] == 'v') {
            val base = raw.substring(0, dot)
            val suffix = raw.substring(dot + 1)
            if (base in FP_TABLE) {
                val width = when (suffix) {
                    "16b", "8h", "4s", "2d" -> 16
                    "8b", "4h", "2s", "1d" -> 8
                    else -> return null
                }
                return base to width
            }
        }
        return null
    }

    fun isZeroReg(text: String): Boolean = text.trim().lowercase() in setOf("xzr", "wzr")
    private fun zeroRegWidth(text: String): Int? = when (text.trim().lowercase()) {
        "xzr" -> 8
        "wzr" -> 4
        else -> null
    }

    fun parseImm(text: String): Long? {
        val s = text.trim()
        val body = if (s.startsWith("#")) s.substring(1).trim() else s
        return NativeValueFlow.number(body)
    }

    private fun parseFloatImm(text: String): Double? {
        val s = text.trim()
        if (!s.startsWith("#")) return null
        val body = s.substring(1).trim()
        return body.toDoubleOrNull()
    }

    private fun readGpr(reg: String, width: Int): Expr {
        val full = Expr.Read(Loc.Reg(reg), 8)
        return if (width == 8) full else Expr.Trunc(full, width)
    }

    private fun readFp(reg: String, width: Int): Expr {
        val full = Expr.Read(Loc.Reg(reg), 16)
        return if (width == 16) full else Expr.Trunc(full, width)
    }

    private fun writeGpr(reg: String, width: Int, value: Expr): List<Effect> {
        if (reg == "sp") return emptyList()
        val v = coerceWidth(value, width)
        return when (width) {
            8 -> listOf(Effect.Write(Loc.Reg(reg), v))
            4 -> listOf(Effect.Write(Loc.Reg(reg), Expr.Ext(v, false, 8)))
            else -> listOf(Effect.Write(Loc.Reg(reg), Expr.Ext(v, false, 8)))
        }
    }

    private fun writeFp(reg: String, width: Int, value: Expr): List<Effect> {
        val v = coerceWidth(value, width)
        return if (width == 16) listOf(Effect.Write(Loc.Reg(reg), v))
        else listOf(Effect.Write(Loc.Reg(reg), Expr.Ext(v, false, 16)))
    }

    private fun writeDst(dst: String, value: Expr): List<Effect>? {
        if (isZeroReg(dst)) return emptyList()
        gpr(dst)?.let { (reg, w) -> return writeGpr(reg, w, value) }
        fp(dst)?.let { (reg, w) -> return writeFp(reg, w, value) }
        return null
    }

    private fun coerceWidth(e: Expr, targetWidth: Int): Expr = when {
        e.width == targetWidth -> e
        e is Expr.Const -> Expr.Const(SsaBuilder.truncate(e.value, targetWidth), targetWidth)
        e.width > targetWidth -> Expr.Trunc(e, targetWidth)
        else -> Expr.Ext(e, false, targetWidth)
    }

    private fun readRegOrImm(text: String, width: Int): Expr? {
        zeroRegWidth(text)?.let { return Expr.Const(0L, width) }
        gpr(text)?.let { (reg, w) ->
            val r = readGpr(reg, w)
            return if (w == width) r else coerceWidth(r, width)
        }
        fp(text)?.let { (reg, w) -> return readFp(reg, w) }
        parseImm(text)?.let { v ->
            val valTrunc = when (width) {
                4 -> v.toInt().toLong()
                2 -> v.toShort().toLong()
                1 -> v.toByte().toLong()
                else -> v
            }
            return Expr.Const(valTrunc, width)
        }
        return null
    }

    /** Apply trailing AArch64 shift/extend modifier such as `lsl #3`, `lsr #9`, `uxtw`, `sxtw #2`. */
    private fun applyModifier(base: Expr, modText: String, targetWidth: Int): Expr? {
        val parts = modText.trim().lowercase().split(Regex("\\s+")).filter { it.isNotEmpty() }
        if (parts.isEmpty()) return null
        val kind = parts[0]
        val shiftAmt = if (parts.size >= 2) parseImm(parts[1]) else 0L
        if (parts.size >= 2 && shiftAmt == null) return null
        val amt = (shiftAmt ?: 0L).toInt()
        return when (kind) {
            "lsl" -> {
                val b = coerceWidth(base, targetWidth)
                when {
                    amt == 0 -> b
                    // Normalize 64-bit scaled addressing (e.g. `add x1, x27, x1, lsl #3` or `[x0, x1, lsl #2]`)
                    // to BinOp.MUL 2/4/8 so downstream compressed-ref and array-index analyses match x86 LEA identically.
                    targetWidth == 8 && amt in 1..3 -> Expr.Binary(BinOp.MUL, b, Expr.Const(1L shl amt, 8), 8)
                    else -> Expr.Binary(BinOp.SHL, b, Expr.Const(amt.toLong(), targetWidth), targetWidth)
                }
            }
            "lsr" -> {
                val b = coerceWidth(base, targetWidth)
                if (amt == 0) b else Expr.Binary(BinOp.SHR, b, Expr.Const(amt.toLong(), targetWidth), targetWidth)
            }
            "asr" -> {
                val b = coerceWidth(base, targetWidth)
                if (amt == 0) b else Expr.Binary(BinOp.SAR, b, Expr.Const(amt.toLong(), targetWidth), targetWidth)
            }
            "ror" -> {
                val b = coerceWidth(base, targetWidth)
                if (amt == 0) b else rotateRight(b, Expr.Const(amt.toLong(), targetWidth), targetWidth)
            }
            "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx" -> {
                val signed = kind.startsWith("s")
                val srcW = when (kind.last()) { 'b' -> 1; 'h' -> 2; 'w' -> 4; else -> 8 }
                val truncated = if (base.width == srcW) base else Expr.Trunc(base, srcW)
                val extended = if (srcW == targetWidth) truncated else Expr.Ext(truncated, signed, targetWidth)
                if (amt == 0) extended else Expr.Binary(BinOp.SHL, extended, Expr.Const(amt.toLong(), targetWidth), targetWidth)
            }
            else -> null
        }
    }

    private fun rotateRight(x: Expr, count: Expr, w: Int): Expr {
        val mask = Expr.Const((w * 8 - 1).toLong(), w)
        val n = Expr.Binary(BinOp.AND, coerceWidth(count, w), mask, w)
        val comp = Expr.Binary(BinOp.AND, Expr.Binary(BinOp.SUB, Expr.Const(0, w), n, w), mask, w)
        return Expr.Binary(BinOp.OR, Expr.Binary(BinOp.SHL, x, comp, w), Expr.Binary(BinOp.SHR, x, n, w), w)
    }

    /** Parsed AArch64 memory addressing mode. */
    sealed interface Mem {
        data class Stack(val offset: Long, val bytes: Int) : Mem
        data class Heap(val address: Expr, val bytes: Int, val writeback: Effect? = null) : Mem
    }

    /**
     * Parse AArch64 memory operands starting at `args[memIdx]`.
     * Handles `[base]`, `[base, #off]`, `[base, #off]!`, `[base], #off`,
     * `[base, idx]`, `[base, idx, lsl #n]`, `[base, wIdx, sxtw/uxtw #n]`.
     */
    fun parseMem(args: List<String>, memIdx: Int, bytes: Int): Mem? {
        if (memIdx >= args.size) return null
        val raw = args[memIdx].trim()
        val preIndex = raw.endsWith("]!")
        val bracket = if (preIndex) raw.dropLast(1) else raw
        if (!bracket.startsWith("[") || !bracket.endsWith("]")) return null
        val postImm = if (!preIndex && memIdx + 1 < args.size) parseImm(args[memIdx + 1]) else null
        if (!preIndex && memIdx + 1 < args.size && postImm == null) return null

        val inner = bracket.substring(1, bracket.length - 1).trim()
        val parts = inner.split(',').map { it.trim() }.filter { it.isNotEmpty() }
        if (parts.isEmpty()) return null
        val basePair = gpr(parts[0]) ?: return null
        val baseReg = basePair.first

        // Simple `[sp]` or `[sp, #off]` without writeback -> stack slot
        if (baseReg == "sp" && !preIndex && postImm == null) {
            if (parts.size == 1) return Mem.Stack(0L, bytes)
            if (parts.size == 2) {
                val off = parseImm(parts[1]) ?: return null
                return Mem.Stack(off, bytes)
            }
            return null
        }

        val baseExpr = readGpr(baseReg, 8)
        if (parts.size == 1) {
            val wb = if (postImm != null && baseReg != "sp") {
                Effect.Write(Loc.Reg(baseReg), Expr.Binary(BinOp.ADD, baseExpr, Expr.Const(postImm, 8), 8))
            } else null
            return Mem.Heap(baseExpr, bytes, wb)
        }

        if (parts.size == 2) {
            parseImm(parts[1])?.let { off ->
                val addr = if (off == 0L) baseExpr else Expr.Binary(BinOp.ADD, baseExpr, Expr.Const(off, 8), 8)
                val wb = if (preIndex && baseReg != "sp") Effect.Write(Loc.Reg(baseReg), addr) else null
                return Mem.Heap(addr, bytes, wb)
            }
            val idxExpr = readRegOrImm(parts[1], 8) ?: return null
            return Mem.Heap(Expr.Binary(BinOp.ADD, baseExpr, idxExpr, 8), bytes)
        }

        if (parts.size == 3) {
            val idxRaw = zeroRegWidth(parts[1])?.let { Expr.Const(0L, it) }
                ?: gpr(parts[1])?.let { (r, w) -> readGpr(r, w) }
                ?: return null
            val modified = applyModifier(idxRaw, parts[2], 8) ?: return null
            return Mem.Heap(Expr.Binary(BinOp.ADD, baseExpr, modified, 8), bytes)
        }

        return null
    }

    private fun isFrameSaveRestore(op: String, a: List<String>): Boolean {
        if (op !in setOf("stp", "ldp") || a.size < 3) return false
        val r0 = gpr(a[0])?.first; val r1 = gpr(a[1])?.first
        val isFpLr = (r0 == "x29" && r1 == "x30") || (r0 == "x30" && r1 == "x29")
        if (!isFpLr) return false
        val mem = a[2].trim().lowercase()
        return mem.startsWith("[sp")
    }

    private fun bitMask(width: Int): Long = if (width >= 64) -1L else (1L shl width) - 1L

    private fun clobberFlags(): Effect = Effect.Write(Loc.Flags, Expr.Unknown("flags", 0))

    override fun effects(insn: X86Semantics.Insn, callTarget: (Long) -> Boolean, terminating: Boolean): List<Effect> {
        val op = insn.mnemonic.lowercase()
        val a = insn.args
        fun unsupported() = listOf(Effect.Unsupported("${insn.mnemonic} ${insn.operands}"))

        // NOPs, barriers, prefetches, pointer auth hints
        when (op) {
            "nop", "hint", "yield", "wfe", "wfi", "sev", "sevl",
            "dmb", "dsb", "isb", "prfm", "prfum",
            "paciasp", "autiasp", "pacibsp", "autibsp", "bti", "clrex" -> return emptyList()
            "brk", "hlt", "udf" -> return listOf(Effect.Terminate)
            "ret" -> return listOf(Effect.Return)
            "b" -> return parseImm(a.firstOrNull().orEmpty())?.let { listOf(Effect.Jump(it)) } ?: unsupported()
            "bl" -> {
                val target = parseImm(a.firstOrNull().orEmpty()) ?: return unsupported()
                val site = CallSite(insn.address, target, null)
                return if (terminating) listOf(Effect.Call(site, CALL_CLOBBERS), Effect.Terminate)
                else listOf(Effect.Call(site, CALL_CLOBBERS))
            }
            "blr" -> {
                val reg = gpr(a.firstOrNull().orEmpty())?.first ?: return unsupported()
                val site = CallSite(insn.address, null, readGpr(reg, 8))
                return if (terminating) listOf(Effect.Call(site, CALL_CLOBBERS), Effect.Terminate)
                else listOf(Effect.Call(site, CALL_CLOBBERS))
            }
            "br" -> return unsupported()
        }

        // Conditional branches b.<cc>
        if (op.startsWith("b.")) {
            val cc = Cc.ofAarch64(op.drop(2)) ?: return unsupported()
            val target = parseImm(a.firstOrNull().orEmpty()) ?: return unsupported()
            return listOf(Effect.Branch(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), target))
        }

        // Compare-and-branch: cbz / cbnz
        if (op == "cbz" || op == "cbnz") {
            if (a.size != 2) return unsupported()
            val (reg, w) = gpr(a[0]) ?: return unsupported()
            val target = parseImm(a[1]) ?: return unsupported()
            val cc = if (op == "cbz") Cc.E else Cc.NE
            val cond = Expr.Cond(cc, Expr.Flags(FlagKind.CMP, readGpr(reg, w), Expr.Const(0L, w), w))
            return listOf(Effect.Branch(cond, target))
        }

        // Test-bit-and-branch: tbz / tbnz
        if (op == "tbz" || op == "tbnz") {
            if (a.size != 3) return unsupported()
            val (reg, w) = gpr(a[0]) ?: return unsupported()
            val bit = parseImm(a[1])?.toInt() ?: return unsupported()
            val target = parseImm(a[2]) ?: return unsupported()
            val effW = if (bit >= 32) 8 else w
            val bitMask = 1L shl bit
            val cc = if (op == "tbz") Cc.E else Cc.NE
            val cond = Expr.Cond(cc, Expr.Flags(FlagKind.TEST, readGpr(reg, effW), Expr.Const(bitMask, effW), effW))
            return listOf(Effect.Branch(cond, target))
        }

        // Frame prologue/epilogue: sp updates and fp/lr save/restore
        if (isFrameSaveRestore(op, a)) return emptyList()
        if (a.isNotEmpty() && gpr(a[0])?.first == "sp" && op in setOf("mov", "add", "sub")) return emptyList()

        // PC-relative address formation
        if (op == "adrp" || op == "adr") {
            if (a.size != 2) return unsupported()
            val (reg, _) = gpr(a[0]) ?: return unsupported()
            val addr = parseImm(a[1]) ?: return unsupported()
            return writeGpr(reg, 8, Expr.Const(addr, 8))
        }

        // Move & wide immediate construction
        when (op) {
            "mov" -> {
                if (a.size != 2) return unsupported()
                // Vector register copy: mov v0.16b, v1.16b
                fp(a[0])?.let { (dReg, dW) ->
                    val (sReg, sW) = fp(a[1]) ?: return unsupported()
                    return writeFp(dReg, dW, readFp(sReg, sW))
                }
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val v = readRegOrImm(a[1], dstW) ?: return unsupported()
                return writeDst(a[0], v) ?: unsupported()
            }
            "movz", "movn" -> {
                if (a.size !in 2..3) return unsupported()
                val (reg, w) = gpr(a[0]) ?: return unsupported()
                val imm = parseImm(a[1]) ?: return unsupported()
                val shift = if (a.size == 3) {
                    val m = a[2].trim().lowercase()
                    if (!m.startsWith("lsl")) return unsupported()
                    parseImm(m.removePrefix("lsl"))?.toInt() ?: return unsupported()
                } else 0
                val raw = (imm and 0xffffL) shl shift
                val value = if (op == "movn") raw.inv() else raw
                return writeGpr(reg, w, Expr.Const(SsaBuilder.truncate(value, w), w))
            }
            "movk" -> {
                if (a.size !in 2..3) return unsupported()
                val (reg, w) = gpr(a[0]) ?: return unsupported()
                val imm = parseImm(a[1]) ?: return unsupported()
                val shift = if (a.size == 3) {
                    val m = a[2].trim().lowercase()
                    if (!m.startsWith("lsl")) return unsupported()
                    parseImm(m.removePrefix("lsl"))?.toInt() ?: return unsupported()
                } else 0
                val cur = readGpr(reg, w)
                val clearMask = SsaBuilder.truncate((0xffffL shl shift).inv(), w)
                val insertBits = SsaBuilder.truncate((imm and 0xffffL) shl shift, w)
                val combined = Expr.Binary(
                    BinOp.OR,
                    Expr.Binary(BinOp.AND, cur, Expr.Const(clearMask, w), w),
                    Expr.Const(insertBits, w),
                    w
                )
                return writeGpr(reg, w, combined)
            }
            "mvn" -> {
                if (a.size !in 2..3) return unsupported()
                val (reg, w) = gpr(a[0]) ?: return unsupported()
                val src0 = readRegOrImm(a[1], w) ?: return unsupported()
                val src = if (a.size == 3) applyModifier(src0, a[2], w) ?: return unsupported() else src0
                return writeGpr(reg, w, Expr.Unary(UnOp.NOT, src, w))
            }
        }

        // Single-register loads
        when (op) {
            "ldr", "ldur", "ldar", "ldaxr", "ldxr",
            "ldrb", "ldurb", "ldarb", "ldaxrb", "ldxrb",
            "ldrh", "ldurh", "ldarh", "ldaxrh", "ldxrh",
            "ldrsb", "ldursb", "ldrsh", "ldursh", "ldrsw", "ldursw" -> {
                if (a.size < 2) return unsupported()
                val dstGpr = gpr(a[0])
                val dstFp = fp(a[0])
                val dstZero = zeroRegWidth(a[0])
                val dstW = dstGpr?.second ?: dstFp?.second ?: dstZero ?: return unsupported()
                val (memBytes, signedExt) = when (op) {
                    "ldrb", "ldurb", "ldarb", "ldaxrb", "ldxrb" -> 1 to false
                    "ldrh", "ldurh", "ldarh", "ldaxrh", "ldxrh" -> 2 to false
                    "ldrsb", "ldursb" -> 1 to true
                    "ldrsh", "ldursh" -> 2 to true
                    "ldrsw", "ldursw" -> 4 to true
                    else -> dstW to false
                }
                // PC-relative literal load: `ldr d0, #0x1002947e0` or `ldr x0, #0x...`
                parseImm(a[1])?.let { litAddr ->
                    val loaded = Expr.Load(Expr.Const(litAddr, 8), memBytes)
                    val value = if (memBytes == dstW) loaded else Expr.Ext(loaded, signedExt, dstW)
                    return writeDst(a[0], value) ?: unsupported()
                }
                val mem = parseMem(a, 1, memBytes) ?: return unsupported()
                val loaded: Expr = when (mem) {
                    is Mem.Stack -> Expr.Read(Loc.Slot(mem.offset), memBytes)
                    is Mem.Heap -> Expr.Load(mem.address, memBytes)
                }
                val value = if (memBytes == dstW) loaded else Expr.Ext(loaded, signedExt, dstW)
                val effects = ArrayList<Effect>()
                effects.addAll(writeDst(a[0], value) ?: return unsupported())
                if (mem is Mem.Heap && mem.writeback != null) effects.add(mem.writeback)
                return effects
            }
        }

        // Single-register stores
        when (op) {
            "str", "stur", "stlr",
            "strb", "sturb", "stlrb",
            "strh", "sturh", "stlrh" -> {
                if (a.size < 2) return unsupported()
                val srcGpr = gpr(a[0])
                val srcFp = fp(a[0])
                val srcZero = zeroRegWidth(a[0])
                val regW = srcGpr?.second ?: srcFp?.second ?: srcZero ?: return unsupported()
                val memBytes = when (op) {
                    "strb", "sturb", "stlrb" -> 1
                    "strh", "sturh", "stlrh" -> 2
                    else -> regW
                }
                val rawVal = readRegOrImm(a[0], regW) ?: return unsupported()
                val value = coerceWidth(rawVal, memBytes)
                val mem = parseMem(a, 1, memBytes) ?: return unsupported()
                val effects = ArrayList<Effect>()
                when (mem) {
                    is Mem.Stack -> effects.add(Effect.Write(Loc.Slot(mem.offset), value))
                    is Mem.Heap -> {
                        effects.add(Effect.Store(mem.address, value, memBytes))
                        if (mem.writeback != null) effects.add(mem.writeback)
                    }
                }
                return effects
            }
        }

        // Pair loads/stores: ldp / ldnp / stp / stnp
        if (op in setOf("ldp", "ldnp", "ldpsw", "stp", "stnp")) {
            if (a.size < 3) return unsupported()
            val w0 = gpr(a[0])?.second ?: fp(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
            val w1 = gpr(a[1])?.second ?: fp(a[1])?.second ?: zeroRegWidth(a[1]) ?: return unsupported()
            val elemBytes = if (op == "ldpsw") 4 else w0
            if (w0 != w1) return unsupported()
            val mem = parseMem(a, 2, elemBytes) ?: return unsupported()
            val effects = ArrayList<Effect>()
            fun nextPairAddr(addr: Expr): Expr =
                if (addr is Expr.Binary && addr.op == BinOp.ADD && addr.b is Expr.Const)
                    Expr.Binary(BinOp.ADD, addr.a, Expr.Const(addr.b.value + elemBytes.toLong(), 8), 8)
                else Expr.Binary(BinOp.ADD, addr, Expr.Const(elemBytes.toLong(), 8), 8)
            if (op.startsWith("ld")) {
                val (v0, v1) = when (mem) {
                    is Mem.Stack -> Expr.Read(Loc.Slot(mem.offset), elemBytes) to
                        Expr.Read(Loc.Slot(mem.offset + elemBytes), elemBytes)
                    is Mem.Heap -> Expr.Load(mem.address, elemBytes) to
                        Expr.Load(nextPairAddr(mem.address), elemBytes)
                }
                val e0 = if (op == "ldpsw") Expr.Ext(v0, true, 8) else v0
                val e1 = if (op == "ldpsw") Expr.Ext(v1, true, 8) else v1
                effects.addAll(writeDst(a[0], e0) ?: return unsupported())
                effects.addAll(writeDst(a[1], e1) ?: return unsupported())
                if (mem is Mem.Heap && mem.writeback != null) effects.add(mem.writeback)
            } else {
                val v0 = readRegOrImm(a[0], elemBytes) ?: return unsupported()
                val v1 = readRegOrImm(a[1], elemBytes) ?: return unsupported()
                when (mem) {
                    is Mem.Stack -> {
                        effects.add(Effect.Write(Loc.Slot(mem.offset), v0))
                        effects.add(Effect.Write(Loc.Slot(mem.offset + elemBytes), v1))
                    }
                    is Mem.Heap -> {
                        effects.add(Effect.Store(mem.address, v0, elemBytes))
                        effects.add(Effect.Store(nextPairAddr(mem.address), v1, elemBytes))
                        if (mem.writeback != null) effects.add(mem.writeback)
                    }
                }
            }
            return effects
        }

        // ALU binary operations: add/adds, sub/subs, and/ands, orr, orn, eor, eon, bic/bics
        when (op) {
            "add", "adds", "sub", "subs", "and", "ands", "orr", "orn", "eor", "eon", "bic", "bics" -> {
                if (a.size !in 3..4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                // Vector bitwise ops (e.g. `eor v0.16b, v0.16b, v0.16b` -> 16B zero)
                val lhs = readRegOrImm(a[1], dstW) ?: return unsupported()
                val rawRhs = zeroRegWidth(a[2])?.let { Expr.Const(0L, it) }
                    ?: gpr(a[2])?.let { (r, w) -> readGpr(r, w) }
                    ?: parseImm(a[2])?.let { Expr.Const(SsaBuilder.truncate(it, dstW), dstW) }
                    ?: return unsupported()
                val rhs = if (a.size == 4) applyModifier(rawRhs, a[3], dstW) ?: return unsupported()
                else coerceWidth(rawRhs, dstW)
                val effRhs = when (op) {
                    "orn", "eon", "bic", "bics" -> Expr.Unary(UnOp.NOT, rhs, dstW)
                    else -> rhs
                }
                val binOp = when (op) {
                    "add", "adds" -> BinOp.ADD
                    "sub", "subs" -> BinOp.SUB
                    "and", "ands", "bic", "bics" -> BinOp.AND
                    "orr", "orn" -> BinOp.OR
                    else -> BinOp.XOR
                }
                val res = Expr.Binary(binOp, lhs, effRhs, dstW)
                val effects = ArrayList<Effect>()
                effects.addAll(writeDst(a[0], res) ?: return unsupported())
                if (op.endsWith("s")) {
                    val flags = when (op) {
                        "subs" -> Expr.Flags(FlagKind.CMP, lhs, rhs, dstW)
                        "ands" -> Expr.Flags(FlagKind.TEST, lhs, rhs, dstW)
                        else -> Expr.Flags(FlagKind.RESULT, res, Expr.Const(0L, dstW), dstW)
                    }
                    effects.add(Effect.Write(Loc.Flags, flags))
                }
                return effects
            }
            "neg", "negs" -> {
                if (a.size !in 2..3) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val rawSrc = readRegOrImm(a[1], dstW) ?: return unsupported()
                val src = if (a.size == 3) applyModifier(rawSrc, a[2], dstW) ?: return unsupported() else rawSrc
                val res = Expr.Unary(UnOp.NEG, src, dstW)
                val effects = ArrayList<Effect>()
                effects.addAll(writeDst(a[0], res) ?: return unsupported())
                if (op == "negs") effects.add(Effect.Write(Loc.Flags, Expr.Flags(FlagKind.CMP, Expr.Const(0L, dstW), src, dstW)))
                return effects
            }
        }

        // Vector zeroing idioms (`eor v0.16b, v0.16b, v0.16b`, `movi v0.2d, #0`, `movi v0.16b, #0`)
        if (op == "eor" && a.size == 3 && fp(a[0]) != null && a[1] == a[2]) {
            val (dReg, dW) = fp(a[0])!!
            return writeFp(dReg, dW, Expr.Const(0L, dW))
        }
        if (op == "movi" && a.size == 2 && fp(a[0]) != null) {
            val (dReg, dW) = fp(a[0])!!
            val imm = parseImm(a[1]) ?: return unsupported()
            if (imm == 0L) return writeFp(dReg, dW, Expr.Const(0L, dW))
            if (imm == 0xffL || imm == -1L) return writeFp(dReg, dW, Expr.Const(-1L, dW))
            return unsupported()
        }

        // Comparisons: cmp / cmn / tst
        when (op) {
            "cmp", "cmn", "tst" -> {
                if (a.size !in 2..3) return unsupported()
                val w = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val lhs = readRegOrImm(a[0], w) ?: return unsupported()
                val rawRhs = zeroRegWidth(a[1])?.let { Expr.Const(0L, it) }
                    ?: gpr(a[1])?.let { (r, rw) -> readGpr(r, rw) }
                    ?: parseImm(a[1])?.let { Expr.Const(SsaBuilder.truncate(it, w), w) }
                    ?: return unsupported()
                val rhs = if (a.size == 3) applyModifier(rawRhs, a[2], w) ?: return unsupported()
                else coerceWidth(rawRhs, w)
                val flags = when (op) {
                    "cmp" -> Expr.Flags(FlagKind.CMP, lhs, rhs, w)
                    "tst" -> Expr.Flags(FlagKind.TEST, lhs, rhs, w)
                    // cmn a, b compares a against -b (only exact for const b or zero-equality)
                    else -> Expr.Flags(FlagKind.CMP, lhs, Expr.Unary(UnOp.NEG, rhs, w), w)
                }
                return listOf(Effect.Write(Loc.Flags, flags))
            }
        }

        // Shifts & rotates
        when (op) {
            "lsl", "lslv", "lsr", "lsrv", "asr", "asrv", "ror", "rorv" -> {
                if (a.size != 3) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val y = readRegOrImm(a[2], dstW) ?: return unsupported()
                val res = when (op) {
                    "lsl", "lslv" -> Expr.Binary(BinOp.SHL, x, y, dstW)
                    "lsr", "lsrv" -> Expr.Binary(BinOp.SHR, x, y, dstW)
                    "asr", "asrv" -> Expr.Binary(BinOp.SAR, x, y, dstW)
                    else -> rotateRight(x, y, dstW)
                }
                return writeDst(a[0], res) ?: unsupported()
            }
        }

        // Bitfield extract / insert / sign & zero extensions
        when (op) {
            "uxtb", "uxth", "uxtw", "sxtb", "sxth", "sxtw" -> {
                if (a.size != 2) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val signed = op.startsWith("s")
                val srcW = when (op.last()) { 'b' -> 1; 'h' -> 2; else -> 4 }
                val raw = readRegOrImm(a[1], gpr(a[1])?.second ?: dstW) ?: return unsupported()
                val trunc = if (raw.width == srcW) raw else Expr.Trunc(raw, srcW)
                val ext = if (srcW == dstW) trunc else Expr.Ext(trunc, signed, dstW)
                return writeDst(a[0], ext) ?: unsupported()
            }
            "ubfx", "sbfx" -> {
                if (a.size != 4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val lsb = parseImm(a[2])?.toInt() ?: return unsupported()
                val width = parseImm(a[3])?.toInt() ?: return unsupported()
                val bits = dstW * 8
                if (lsb < 0 || width <= 0 || lsb + width > bits) return unsupported()
                val res: Expr = if (op == "ubfx") {
                    val shifted = if (lsb == 0) x else Expr.Binary(BinOp.SHR, x, Expr.Const(lsb.toLong(), dstW), dstW)
                    if (lsb + width == bits) shifted
                    else Expr.Binary(BinOp.AND, shifted, Expr.Const(bitMask(width), dstW), dstW)
                } else {
                    val leftAmt = bits - (lsb + width)
                    val rightAmt = bits - width
                    val left = if (leftAmt == 0) x else Expr.Binary(BinOp.SHL, x, Expr.Const(leftAmt.toLong(), dstW), dstW)
                    if (rightAmt == 0) left else Expr.Binary(BinOp.SAR, left, Expr.Const(rightAmt.toLong(), dstW), dstW)
                }
                return writeDst(a[0], res) ?: unsupported()
            }
            "ubfiz", "sbfiz" -> {
                if (a.size != 4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val lsb = parseImm(a[2])?.toInt() ?: return unsupported()
                val width = parseImm(a[3])?.toInt() ?: return unsupported()
                val bits = dstW * 8
                if (lsb < 0 || width <= 0 || lsb + width > bits) return unsupported()
                val prepared: Expr = if (op == "ubfiz") {
                    if (lsb + width == bits) x
                    else Expr.Binary(BinOp.AND, x, Expr.Const(bitMask(width), dstW), dstW)
                } else {
                    val shift = bits - width
                    if (shift == 0) x
                    else Expr.Binary(BinOp.SAR, Expr.Binary(BinOp.SHL, x, Expr.Const(shift.toLong(), dstW), dstW), Expr.Const(shift.toLong(), dstW), dstW)
                }
                val res = if (lsb == 0) prepared else Expr.Binary(BinOp.SHL, prepared, Expr.Const(lsb.toLong(), dstW), dstW)
                return writeDst(a[0], res) ?: unsupported()
            }
            "bfi", "bfxil" -> {
                if (a.size != 4) return unsupported()
                val (reg, dstW) = gpr(a[0]) ?: return unsupported()
                val dstVal = readGpr(reg, dstW)
                val src = readRegOrImm(a[1], dstW) ?: return unsupported()
                val lsb = parseImm(a[2])?.toInt() ?: return unsupported()
                val width = parseImm(a[3])?.toInt() ?: return unsupported()
                val mask = bitMask(width)
                val res = if (op == "bfi") {
                    val cleared = Expr.Binary(BinOp.AND, dstVal, Expr.Const(SsaBuilder.truncate((mask shl lsb).inv(), dstW), dstW), dstW)
                    val ins = Expr.Binary(BinOp.SHL, Expr.Binary(BinOp.AND, src, Expr.Const(mask, dstW), dstW), Expr.Const(lsb.toLong(), dstW), dstW)
                    Expr.Binary(BinOp.OR, cleared, ins, dstW)
                } else {
                    val cleared = Expr.Binary(BinOp.AND, dstVal, Expr.Const(SsaBuilder.truncate(mask.inv(), dstW), dstW), dstW)
                    val ext = Expr.Binary(BinOp.AND, Expr.Binary(BinOp.SHR, src, Expr.Const(lsb.toLong(), dstW), dstW), Expr.Const(mask, dstW), dstW)
                    Expr.Binary(BinOp.OR, cleared, ext, dstW)
                }
                return writeGpr(reg, dstW, res)
            }
            "extr" -> {
                if (a.size != 4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val rn = readRegOrImm(a[1], dstW) ?: return unsupported()
                val rm = readRegOrImm(a[2], dstW) ?: return unsupported()
                val lsb = parseImm(a[3])?.toInt() ?: return unsupported()
                val bits = dstW * 8
                val res = if (lsb == 0) rm
                else Expr.Binary(
                    BinOp.OR,
                    Expr.Binary(BinOp.SHR, rm, Expr.Const(lsb.toLong(), dstW), dstW),
                    Expr.Binary(BinOp.SHL, rn, Expr.Const((bits - lsb).toLong(), dstW), dstW),
                    dstW
                )
                return writeDst(a[0], res) ?: unsupported()
            }
            "clz" -> {
                if (a.size != 2) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                return writeDst(a[0], Expr.Unary(UnOp.CLZ, x, dstW)) ?: unsupported()
            }
        }

        // Multiply & divide
        when (op) {
            "mul", "mneg" -> {
                if (a.size != 3) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val y = readRegOrImm(a[2], dstW) ?: return unsupported()
                val prod = Expr.Binary(BinOp.MUL, x, y, dstW)
                val res = if (op == "mneg") Expr.Unary(UnOp.NEG, prod, dstW) else prod
                return writeDst(a[0], res) ?: unsupported()
            }
            "madd", "msub" -> {
                if (a.size != 4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val y = readRegOrImm(a[2], dstW) ?: return unsupported()
                val acc = readRegOrImm(a[3], dstW) ?: return unsupported()
                val prod = Expr.Binary(BinOp.MUL, x, y, dstW)
                val res = if (op == "madd") Expr.Binary(BinOp.ADD, acc, prod, dstW)
                else Expr.Binary(BinOp.SUB, acc, prod, dstW)
                return writeDst(a[0], res) ?: unsupported()
            }
            "smull", "umull", "smnegl", "umnegl" -> {
                if (a.size != 3) return unsupported()
                val signed = op.startsWith("s")
                val x = Expr.Ext(readRegOrImm(a[1], 4) ?: return unsupported(), signed, 8)
                val y = Expr.Ext(readRegOrImm(a[2], 4) ?: return unsupported(), signed, 8)
                val prod = Expr.Binary(BinOp.MUL, x, y, 8)
                val res = if (op.endsWith("negl")) Expr.Unary(UnOp.NEG, prod, 8) else prod
                return writeDst(a[0], res) ?: unsupported()
            }
            "smaddl", "umaddl", "smsubl", "umsubl" -> {
                if (a.size != 4) return unsupported()
                val signed = op.startsWith("s")
                val x = Expr.Ext(readRegOrImm(a[1], 4) ?: return unsupported(), signed, 8)
                val y = Expr.Ext(readRegOrImm(a[2], 4) ?: return unsupported(), signed, 8)
                val acc = readRegOrImm(a[3], 8) ?: return unsupported()
                val prod = Expr.Binary(BinOp.MUL, x, y, 8)
                val res = if (op.contains("add")) Expr.Binary(BinOp.ADD, acc, prod, 8)
                else Expr.Binary(BinOp.SUB, acc, prod, 8)
                return writeDst(a[0], res) ?: unsupported()
            }
            "smulh", "umulh" -> {
                if (a.size != 3) return unsupported()
                val x = readRegOrImm(a[1], 8) ?: return unsupported()
                val y = readRegOrImm(a[2], 8) ?: return unsupported()
                val bin = if (op == "smulh") BinOp.MULHS else BinOp.MULHU
                return writeDst(a[0], Expr.Binary(bin, x, y, 8)) ?: unsupported()
            }
            "sdiv", "udiv" -> {
                if (a.size != 3) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val x = readRegOrImm(a[1], dstW) ?: return unsupported()
                val y = readRegOrImm(a[2], dstW) ?: return unsupported()
                val bin = if (op == "sdiv") BinOp.SDIV else BinOp.UDIV
                return writeDst(a[0], Expr.Binary(bin, x, y, dstW)) ?: unsupported()
            }
        }

        // Conditional select / set / increment / invert / negate
        when (op) {
            "csel", "csinc", "csinv", "csneg" -> {
                if (a.size != 4) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val cc = Cc.ofAarch64(a[3]) ?: return unsupported()
                val yes = readRegOrImm(a[1], dstW) ?: return unsupported()
                val rawNo = readRegOrImm(a[2], dstW) ?: return unsupported()
                val no = when (op) {
                    "csinc" -> Expr.Binary(BinOp.ADD, rawNo, Expr.Const(1L, dstW), dstW)
                    "csinv" -> Expr.Unary(UnOp.NOT, rawNo, dstW)
                    "csneg" -> Expr.Unary(UnOp.NEG, rawNo, dstW)
                    else -> rawNo
                }
                return writeDst(a[0], Expr.Select(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), yes, no, dstW)) ?: unsupported()
            }
            "cset", "csetm" -> {
                if (a.size != 2) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val cc = Cc.ofAarch64(a[1]) ?: return unsupported()
                val cond = Expr.Cond(cc, Expr.Read(Loc.Flags, 0))
                val res = if (op == "cset") Expr.BoolToInt(cond, dstW)
                else Expr.Select(cond, Expr.Const(-1L, dstW), Expr.Const(0L, dstW), dstW)
                return writeDst(a[0], res) ?: unsupported()
            }
            "cinc", "cinv", "cneg" -> {
                if (a.size != 3) return unsupported()
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val src = readRegOrImm(a[1], dstW) ?: return unsupported()
                val cc = Cc.ofAarch64(a[2]) ?: return unsupported()
                val yes = when (op) {
                    "cinc" -> Expr.Binary(BinOp.ADD, src, Expr.Const(1L, dstW), dstW)
                    "cinv" -> Expr.Unary(UnOp.NOT, src, dstW)
                    else -> Expr.Unary(UnOp.NEG, src, dstW)
                }
                return writeDst(a[0], Expr.Select(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), yes, src, dstW)) ?: unsupported()
            }
        }

        // LSE atomic operations (ARMv8.1+, standard on Apple Silicon & GraalVM 25)
        when (op) {
            "cas", "casa", "casl", "casal",
            "casb", "casab", "caslb", "casalb",
            "cash", "casah", "caslh", "casalh" -> {
                if (a.size != 3) return unsupported()
                val (sReg, regW) = gpr(a[0]) ?: return unsupported()
                val memBytes = when {
                    op.contains("b") -> 1
                    op.contains("h") -> 2
                    else -> regW
                }
                val mem = parseMem(a, 2, memBytes) as? Mem.Heap ?: return unsupported()
                val old = Expr.Load(mem.address, memBytes)
                val expected = readGpr(sReg, memBytes)
                val newVal = readRegOrImm(a[1], memBytes) ?: return unsupported()
                val equal = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, expected, old, memBytes))
                return listOf(Effect.Store(mem.address, Expr.Select(equal, newVal, old, memBytes), memBytes)) +
                    writeGpr(sReg, regW, coerceWidth(old, regW))
            }
            "ldadd", "ldadda", "ldaddl", "ldaddal",
            "ldaddb", "ldaddab", "ldaddlb", "ldaddalb",
            "ldaddh", "ldaddah", "ldaddlh", "ldaddalh" -> {
                if (a.size != 3) return unsupported()
                val regW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val memBytes = when {
                    op.endsWith("b") || op.contains("ab") || op.contains("lb") -> 1
                    op.endsWith("h") || op.contains("ah") || op.contains("lh") -> 2
                    else -> regW
                }
                val mem = parseMem(a, 2, memBytes) as? Mem.Heap ?: return unsupported()
                val delta = readRegOrImm(a[0], memBytes) ?: return unsupported()
                val old = Expr.Load(mem.address, memBytes)
                val sum = Expr.Binary(BinOp.ADD, old, delta, memBytes)
                val effects = ArrayList<Effect>()
                effects.add(Effect.Store(mem.address, sum, memBytes))
                effects.addAll(writeDst(a[1], old) ?: return unsupported())
                return effects
            }
            "swp", "swpa", "swpl", "swpal" -> {
                if (a.size != 3) return unsupported()
                val regW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return unsupported()
                val mem = parseMem(a, 2, regW) as? Mem.Heap ?: return unsupported()
                val newVal = readRegOrImm(a[0], regW) ?: return unsupported()
                val old = Expr.Load(mem.address, regW)
                val effects = ArrayList<Effect>()
                effects.add(Effect.Store(mem.address, newVal, regW))
                effects.addAll(writeDst(a[1], old) ?: return unsupported())
                return effects
            }
            "stxr", "stlxr", "stxrb", "stlxrb", "stxrh", "stlxrh" -> {
                if (a.size != 3) return unsupported()
                val regW = gpr(a[1])?.second ?: zeroRegWidth(a[1]) ?: return unsupported()
                val memBytes = when {
                    op.endsWith("b") -> 1
                    op.endsWith("h") -> 2
                    else -> regW
                }
                val mem = parseMem(a, 2, memBytes) as? Mem.Heap ?: return unsupported()
                val v = readRegOrImm(a[1], memBytes) ?: return unsupported()
                val effects = ArrayList<Effect>()
                effects.add(Effect.Store(mem.address, v, memBytes))
                // Status register gets 0 on success
                effects.addAll(writeDst(a[0], Expr.Const(0L, 4)) ?: return unsupported())
                return effects
            }
        }

        return floating(op, a) ?: unsupported()
    }

    private fun floating(op: String, a: List<String>): List<Effect>? {
        fun fpSrc(text: String, expectedW: Int): Expr? {
            fp(text)?.let { (r, w) -> return readFp(r, w) }
            parseFloatImm(text)?.let { d ->
                val bits = if (expectedW == 4) java.lang.Float.floatToRawIntBits(d.toFloat()).toLong()
                else java.lang.Double.doubleToRawLongBits(d)
                return Expr.Const(bits, expectedW)
            }
            return null
        }

        when (op) {
            "fmov" -> {
                if (a.size != 2) return null
                fp(a[0])?.let { (dReg, dW) ->
                    // FP immediate, e.g. `fmov d0, #13.00000000`
                    parseFloatImm(a[1])?.let { d ->
                        val bits = if (dW == 4) java.lang.Float.floatToRawIntBits(d.toFloat()).toLong()
                        else java.lang.Double.doubleToRawLongBits(d)
                        return writeFp(dReg, dW, Expr.Const(bits, dW))
                    }
                    // FP-to-FP or GPR-to-FP
                    fp(a[1])?.let { (sReg, sW) -> return writeFp(dReg, dW, readFp(sReg, sW)) }
                    val gVal = readRegOrImm(a[1], dW) ?: return null
                    return writeFp(dReg, dW, gVal)
                }
                // FP-to-GPR
                gpr(a[0])?.let { (dReg, dW) ->
                    val (sReg, sW) = fp(a[1]) ?: return null
                    return writeGpr(dReg, dW, coerceWidth(readFp(sReg, sW), dW))
                }
                return null
            }
            "fadd", "fsub", "fmul", "fdiv", "fmin", "fmax", "fminnm", "fmaxnm" -> {
                if (a.size != 3) return null
                val (dReg, w) = fp(a[0]) ?: return null
                val lhs = fpSrc(a[1], w) ?: return null
                val rhs = fpSrc(a[2], w) ?: return null
                val kind = when (op) {
                    "fadd" -> "add"
                    "fsub" -> "sub"
                    "fmul" -> "mul"
                    "fdiv" -> "div"
                    "fmin", "fminnm" -> "min"
                    else -> "max"
                }
                return writeFp(dReg, w, Expr.Float(kind, listOf(lhs, rhs), w))
            }
            "fmadd", "fmsub", "fnmadd", "fnmsub" -> {
                if (a.size != 4) return null
                val (dReg, w) = fp(a[0]) ?: return null
                val x = fpSrc(a[1], w) ?: return null
                val y = fpSrc(a[2], w) ?: return null
                val acc = fpSrc(a[3], w) ?: return null
                val prod = Expr.Float("mul", listOf(x, y), w)
                val res = when (op) {
                    "fmadd" -> Expr.Float("add", listOf(acc, prod), w)
                    "fmsub" -> Expr.Float("sub", listOf(acc, prod), w)
                    "fnmadd" -> Expr.Float("neg", listOf(Expr.Float("add", listOf(acc, prod), w)), w)
                    else -> Expr.Float("sub", listOf(prod, acc), w)
                }
                return writeFp(dReg, w, res)
            }
            "fsqrt", "fneg", "fabs" -> {
                if (a.size != 2) return null
                val (dReg, w) = fp(a[0]) ?: return null
                val x = fpSrc(a[1], w) ?: return null
                return writeFp(dReg, w, Expr.Float(op.drop(1), listOf(x), w))
            }
            "fcmp", "fcmpe" -> {
                if (a.size != 2) return null
                val (_, w) = fp(a[0]) ?: return null
                val lhs = fpSrc(a[0], w) ?: return null
                val rhs = fpSrc(a[1], w) ?: return null
                return listOf(Effect.Write(Loc.Flags, Expr.Flags(FlagKind.ARM_FCMP, lhs, rhs, w)))
            }
            "fcsel" -> {
                if (a.size != 4) return null
                val (dReg, w) = fp(a[0]) ?: return null
                val yes = fpSrc(a[1], w) ?: return null
                val no = fpSrc(a[2], w) ?: return null
                val cc = Cc.ofAarch64(a[3]) ?: return null
                return writeFp(dReg, w, Expr.Select(Expr.Cond(cc, Expr.Read(Loc.Flags, 0)), yes, no, w))
            }
            "fcvt" -> {
                if (a.size != 2) return null
                val (dReg, dw) = fp(a[0]) ?: return null
                val (sReg, sw) = fp(a[1]) ?: return null
                return writeFp(dReg, dw, Expr.Float("f2f", listOf(readFp(sReg, sw)), dw))
            }
            "scvtf" -> {
                if (a.size != 2) return null
                val (dReg, dw) = fp(a[0]) ?: return null
                val iw = gpr(a[1])?.second ?: zeroRegWidth(a[1]) ?: return null
                val x = readRegOrImm(a[1], iw) ?: return null
                return writeFp(dReg, dw, Expr.Float("i2f", listOf(x), dw))
            }
            "fcvtzs" -> {
                if (a.size != 2) return null
                val dstW = gpr(a[0])?.second ?: zeroRegWidth(a[0]) ?: return null
                val (sReg, sw) = fp(a[1]) ?: return null
                return writeDst(a[0], Expr.Float("f2i", listOf(readFp(sReg, sw)), dstW))
            }
            "frintn", "frintm", "frintp", "frintz", "frinta" -> {
                if (a.size != 2) return null
                val (dReg, w) = fp(a[0]) ?: return null
                val x = fpSrc(a[1], w) ?: return null
                val mode = when (op) {
                    "frintn" -> 0
                    "frintm" -> 1
                    "frintp" -> 2
                    "frintz" -> 3
                    else -> return null
                }
                return writeFp(dReg, w, Expr.Float("round$mode", listOf(x), w))
            }
        }
        return null
    }
}
