package io.vlinx.image.analyzer.core

/*
 * 新核心的中间表示。
 *
 * 值只以表达式树的形式存在，打印只在最后一步发生，任何阶段都不经过文本再解析。
 * 位置(寄存器、栈槽、标志位)是机器层的概念；进入 SSA 之后，每次写入产生一个
 * 只定义一次的值(SsaValue)，读取引用的是到达的那个值，而不是寄存器"当前内容"。
 */

/** 可以被写入的机器位置。寄存器一律用 64 位的基础名(rax、r8、xmm0)。 */
sealed interface Loc {
    data class Reg(val name: String) : Loc { override fun toString() = name }
    /** 相对进入方法体后固定的 rsp 的栈槽。宽度不同的访问若重叠，方法不支持。 */
    data class Slot(val offset: Long) : Loc { override fun toString() = "slot${offset}" }
    /** 条件标志：最后一条设置标志位的指令的比较语义。 */
    data object Flags : Loc { override fun toString() = "flags" }
}

/** 位运算与算术。宽度按字节计(1/2/4/8)。 */
enum class BinOp(val symbol: String) {
    ADD("+"), SUB("-"), MUL("*"), AND("&"), OR("|"), XOR("^"), SHL("<<"), SHR(">>>"), SAR(">>"),
    /** 有符号乘法的高半部 */
    MULHS("mulhs"), MULHU("mulhu"), SDIV("/"), SREM("%"), UDIV("udiv"), UREM("urem")
}

enum class UnOp(val symbol: String) { NEG("-"), NOT("~"), CLZ("clz") }

/** 条件码，规范化后的名字（同时映射 x86 与 AArch64 条件码）。 */
enum class Cc { E, NE, L, LE, G, GE, B, BE, A, AE, S, NS, P, NP, O, NO;
    companion object {
        fun of(suffix: String): Cc? = when (suffix) {
            "e", "z" -> E; "ne", "nz" -> NE
            "l", "nge" -> L; "le", "ng" -> LE; "g", "nle" -> G; "ge", "nl" -> GE
            "b", "c", "nae" -> B; "be", "na" -> BE; "a", "nbe" -> A; "ae", "nb", "nc" -> AE
            "s" -> S; "ns" -> NS; "p", "pe" -> P; "np", "po" -> NP; "o" -> O; "no" -> NO
            else -> null
        }

        fun ofAarch64(suffix: String): Cc? = when (suffix.lowercase()) {
            "eq" -> E; "ne" -> NE
            "lt" -> L; "le" -> LE; "gt" -> G; "ge" -> GE
            "lo", "cc" -> B; "ls" -> BE; "hi" -> A; "hs", "cs" -> AE
            "mi" -> S; "pl" -> NS
            "vs" -> O; "vc" -> NO
            else -> null
        }
    }
    fun negate(): Cc = when (this) {
        E -> NE; NE -> E; L -> GE; GE -> L; LE -> G; G -> LE; B -> AE; AE -> B; BE -> A; A -> BE
        S -> NS; NS -> S; P -> NP; NP -> P; O -> NO; NO -> O
    }
}

/** 表达式树。width 是结果的字节宽度；布尔值(条件)宽度为 1。 */
sealed interface Expr {
    val width: Int

    data class Const(val value: Long, override val width: Int) : Expr {
        override fun toString() = if (width == 8) "${value}L" else value.toString()
    }
    /** 引用一个 SSA 值 */
    data class Use(val value: SsaValue) : Expr {
        override val width get() = value.width
        override fun toString() = value.name
    }
    /** 方法入口时某个位置的值(实参、线程寄存器、堆基址等) */
    data class Entry(val loc: Loc, override val width: Int) : Expr { override fun toString() = "entry($loc)" }
    data class Unary(val op: UnOp, val a: Expr, override val width: Int) : Expr {
        override fun toString() = "(${op.symbol}$a)"
    }
    data class Binary(val op: BinOp, val a: Expr, val b: Expr, override val width: Int) : Expr {
        override fun toString() = "($a ${op.symbol}${if (width == 8) "L" else ""} $b)"
    }
    /** 截断到低 width 字节 */
    data class Trunc(val a: Expr, override val width: Int) : Expr { override fun toString() = "trunc$width($a)" }
    /** 从 a.width 扩展到 width 字节，signed 表示符号扩展 */
    data class Ext(val a: Expr, val signed: Boolean, override val width: Int) : Expr {
        override fun toString() = "${if (signed) "sext" else "zext"}$width($a)"
    }
    /** 把 b(低 bytes 字节)写入 a 的低位，其余位保持 a 的：8/16 位部分写入 */
    data class Insert(val a: Expr, val b: Expr, override val width: Int) : Expr {
        override fun toString() = "insert($a, $b)"
    }
    /** 标志位：cmp 为 a-b，test 为 a&b，arith 为某次运算的结果(只支持 ZF/SF 类条件) */
    data class Flags(val kind: FlagKind, val a: Expr, val b: Expr, val operandWidth: Int) : Expr {
        override val width get() = 0
        override fun toString() = "${kind.name.lowercase()}$operandWidth($a, $b)"
    }
    /** 条件：对标志值取条件码，结果是布尔 */
    data class Cond(val cc: Cc, val flags: Expr) : Expr {
        override val width get() = 1
        override fun toString() = "${cc.name.lowercase()}($flags)"
    }
    data class Select(val cond: Expr, val yes: Expr, val no: Expr, override val width: Int) : Expr {
        override fun toString() = "($cond ? $yes : $no)"
    }
    /** 布尔转 0/1 整数 */
    data class BoolToInt(val cond: Expr, override val width: Int) : Expr { override fun toString() = "int($cond)" }
    /** 内存读。地址是 64 位表达式 */
    data class Load(val address: Expr, override val width: Int) : Expr { override fun toString() = "load$width[$address]" }
    /** 调用结果 */
    data class CallResult(val call: CallSite, val loc: Loc, override val width: Int) : Expr {
        override fun toString() = "ret@${call.address.toString(16)}.$loc"
    }
    /** SSA 之前对位置的读取；SSA 重命名后被替换成 Use 或 Entry */
    data class Read(val loc: Loc, override val width: Int) : Expr { override fun toString() = "read($loc)" }
    /** 浮点运算与转换。kind 为 add/sub/mul/div/sqrt/i2f/f2i/f2f 等 */
    data class Float(val kind: String, val args: List<Expr>, override val width: Int) : Expr {
        override fun toString() = "f$kind$width(${args.joinToString()})"
    }
    /**
     * 一次无副作用的 API 调用，结果是布尔。只由 PureRegions 产生：一整段内联展开的判断代码
     * 经执行核验与该 API 行为一致后，换成这一个节点。args 含接收者。
     */
    data class Apply(val owner: String, val name: String, val descriptor: String, val args: List<Expr>, override val width: Int) : Expr {
        override fun toString() = "$owner.$name(${args.joinToString()})"
    }
    /** 调用抛出、经异常边到达处理块的异常对象 */
    data class Caught(val call: CallSite) : Expr {
        override val width get() = 8
        override fun toString() = "caught@${call.address.toString(16)}"
    }
    /** 语义层无法建模的值。出现在需要的地方时，方法退回旧流水线 */
    data class Unknown(val reason: String, override val width: Int) : Expr { override fun toString() = "unknown($reason)" }
}

enum class FlagKind { CMP, TEST, RESULT, FCMP, ARM_FCMP }

/** 调用点。env 记录调用瞬间每个位置到达的 SSA 值，供语义层按签名取实参。 */
class CallSite(val address: Long, val target: Long?, var indirect: Expr?) {
    var env: Map<Loc, Expr> = emptyMap()
    /** 本方法里接住这个调用抛出的异常的处理块(异常边的目标) */
    var handlers: Set<Long> = emptySet()
    override fun toString() = "call 0x${address.toString(16)}" + (target?.let { " -> 0x${it.toString(16)}" } ?: " -> $indirect")
}

/** SSA 值：一次写入。def 为定义它的表达式；phi 的 def 为 null，operands 在 phiInputs 中。 */
class SsaValue(val id: Int, val loc: Loc, val width: Int, var block: Long, val address: Long) {
    var def: Expr? = null
    /** phi：前驱块起始地址 → 该前驱末尾到达的值 */
    var phiInputs: MutableMap<Long, Expr>? = null
    /** 剪枝后仍被使用 */
    var live = false
    val isPhi get() = phiInputs != null
    val name get() = "v$id"
    override fun toString() = if (isPhi) "$name = phi(${phiInputs!!.entries.joinToString { "0x${it.key.toString(16)}: ${it.value}" }})"
        else "$name:$loc = $def"
}
