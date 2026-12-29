package io.vlinx.image.analyzer.core

import io.vlinx.image.analyzer.binfile.Aarch64BinaryFile
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow

/**
 * Target platform calling convention and reserved-register contract for SVM native images,
 * proved from SubstrateVM `SubstrateAMD64RegisterConfig` / `SubstrateAArch64RegisterConfig`
 * and compiled binaries (Linux x86_64, Windows x86_64, macOS AArch64).
 */
enum class TargetAbi(
    val arch: String,
    val isAarch64: Boolean,
    val heapBaseReg: String,
    val threadReg: String,
    val stackPtrReg: String,
    val intReturnReg: String,
    val fpReturnReg: String,
    val caughtReg: String,
    val javaIntParams: List<String>,
    val javaFpParams: List<String>,
    val nativeIntParams: List<String>,
    val defaultCallInsnSize: Int,
    val defaultStackParamBase: Long,
    val incomingStackParamBase: Long,
    val callPreservedFixed: Set<String>,
    val fpRegPrefix: String,
    val framePointerReg: String
) {
    LINUX_AMD64(
        arch = "amd64",
        isAarch64 = false,
        heapBaseReg = "r14",
        threadReg = "r15",
        stackPtrReg = "rsp",
        intReturnReg = "rax",
        fpReturnReg = "xmm0",
        caughtReg = "rax",
        javaIntParams = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
        javaFpParams = (0..7).map { "xmm$it" },
        nativeIntParams = listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
        defaultCallInsnSize = 5,
        defaultStackParamBase = 8L,
        incomingStackParamBase = 16L,
        callPreservedFixed = setOf("rsp", "r14", "r15"),
        fpRegPrefix = "xmm",
        framePointerReg = "rbp"
    ),
    WINDOWS_AMD64(
        arch = "amd64",
        isAarch64 = false,
        heapBaseReg = "r14",
        threadReg = "r15",
        stackPtrReg = "rsp",
        intReturnReg = "rax",
        fpReturnReg = "xmm0",
        caughtReg = "rax",
        javaIntParams = listOf("rdx", "r8", "r9", "rdi", "rsi", "rcx"),
        javaFpParams = listOf("xmm0", "xmm1", "xmm2", "xmm3"),
        nativeIntParams = listOf("rcx", "rdx", "r8", "r9"),
        defaultCallInsnSize = 5,
        defaultStackParamBase = 8L,
        incomingStackParamBase = 16L,
        callPreservedFixed = setOf("rsp", "r14", "r15"),
        fpRegPrefix = "xmm",
        framePointerReg = "rbp"
    ),
    DARWIN_AARCH64(
        arch = "aarch64",
        isAarch64 = true,
        heapBaseReg = "x27",
        threadReg = "x28",
        stackPtrReg = "sp",
        intReturnReg = "x0",
        fpReturnReg = "v0",
        caughtReg = "x0",
        javaIntParams = (0..7).map { "x$it" },
        javaFpParams = (0..7).map { "v$it" },
        nativeIntParams = (0..7).map { "x$it" },
        defaultCallInsnSize = 4,
        defaultStackParamBase = 8L,
        incomingStackParamBase = 8L,
        callPreservedFixed = setOf("sp", "x27", "x28", "x29", "x18"),
        fpRegPrefix = "v",
        framePointerReg = "x29"
    );

    val heapBaseLoc: Loc.Reg = Loc.Reg(heapBaseReg)
    val threadLoc: Loc.Reg = Loc.Reg(threadReg)
    val spLoc: Loc.Reg = Loc.Reg(stackPtrReg)
    val stackPtrLoc: Loc.Reg get() = spLoc
    val intRetLoc: Loc.Reg = Loc.Reg(intReturnReg)
    val intReturnLoc: Loc.Reg get() = intRetLoc
    val fpRetLoc: Loc.Reg = Loc.Reg(fpReturnReg)
    val fpReturnLoc: Loc.Reg get() = fpRetLoc
    val caughtLoc: Loc.Reg = Loc.Reg(caughtReg)

    val intParamLocs: List<Loc.Reg> = javaIntParams.map { Loc.Reg(it) }
    val javaIntParamLocs: List<Loc.Reg> get() = intParamLocs
    val fpParamLocs: List<Loc.Reg> = javaFpParams.map { Loc.Reg(it) }
    val javaFpParamLocs: List<Loc.Reg> get() = fpParamLocs
    val argLocs: List<Loc> = intParamLocs + fpParamLocs
    val allJavaParamRegNames: Set<String> = (javaIntParams + javaFpParams).toSet()
    val allJavaParamLocs: List<Loc.Reg> = intParamLocs + fpParamLocs
    val intParamSet: Set<String> = javaIntParams.toSet()
    val argLocSet: Set<Loc> = argLocs.toSet()
    val allJavaParamLocSet: Set<Loc> get() = argLocSet

    fun intArg(index: Int): Loc.Reg = intParamLocs[index]
    fun intArgLoc(index: Int): Loc.Reg = intParamLocs[index]
    fun intArgReg(index: Int): String = javaIntParams[index]
    fun fpArg(index: Int): Loc.Reg = fpParamLocs[index]
    fun fpArgLoc(index: Int): Loc.Reg = fpParamLocs[index]
    fun fpArgReg(index: Int): String = javaFpParams[index]

    fun intArg(site: CallSite, index: Int): Expr? = site.env[intParamLocs[index]]
    fun fpArg(site: CallSite, index: Int): Expr? = site.env[fpParamLocs[index]]
    fun intArgIndex(loc: Loc): Int = if (loc is Loc.Reg) javaIntParams.indexOf(loc.name) else -1
    fun fpArgIndex(loc: Loc): Int = if (loc is Loc.Reg) javaFpParams.indexOf(loc.name) else -1

    fun isFpReg(name: String): Boolean = if (isAarch64) {
        name.length >= 2 && name[0] in charArrayOf('v', 'd', 's', 'q') && name[1].isDigit()
    } else {
        (name.startsWith("xmm") || name.startsWith("ymm")) && name.length > 3 && name[3].isDigit()
    }

    fun isFpLoc(loc: Loc): Boolean = loc is Loc.Reg && isFpReg(loc.name)
    fun regWidth(name: String): Int = if (isFpReg(name)) 16 else 8
    fun isArgumentLocation(loc: Loc): Boolean = loc in argLocSet || loc is Loc.Slot

    internal fun callReturnIp(address: Long, flow: NativeValueFlow? = null): Long =
        address + (flow?.instructions?.get(address)?.size ?: defaultCallInsnSize)
    internal fun callReturnIp(site: CallSite, flow: NativeValueFlow): Long = callReturnIp(site.address, flow)

    fun semantics(): IsaSemantics = if (isAarch64) Aarch64Semantics else X86Semantics
    val callClobbers: Set<Loc> get() = if (isAarch64) Aarch64Semantics.CALL_CLOBBERS else X86Semantics.CALL_CLOBBERS

    companion object {
        private val currentAbi = ThreadLocal.withInitial { LINUX_AMD64 }

        fun current(): TargetAbi = currentAbi.get()

        inline fun <T> withAbi(abi: TargetAbi, block: () -> T): T {
            val prev = current()
            if (prev == abi) return block()
            setCurrent(abi)
            return try {
                block()
            } finally {
                setCurrent(prev)
            }
        }

        @PublishedApi
        internal fun setCurrent(abi: TargetAbi) {
            currentAbi.set(abi)
        }

        fun of(binary: BinaryFile): TargetAbi = when {
            binary is Aarch64BinaryFile || binary.getArch() == "aarch64" -> DARWIN_AARCH64
            binary.binType == Constants.BinType.PE -> WINDOWS_AMD64
            else -> LINUX_AMD64
        }

        fun isHeapBase(loc: Loc): Boolean = loc == LINUX_AMD64.heapBaseLoc || loc == DARWIN_AARCH64.heapBaseLoc
        fun isThread(loc: Loc): Boolean = loc == LINUX_AMD64.threadLoc || loc == DARWIN_AARCH64.threadLoc
        fun isSp(loc: Loc): Boolean = loc == LINUX_AMD64.spLoc || loc == DARWIN_AARCH64.spLoc
        fun isIntReturn(loc: Loc): Boolean = loc == LINUX_AMD64.intRetLoc || loc == DARWIN_AARCH64.intRetLoc
        fun isFpReturn(loc: Loc): Boolean = loc == LINUX_AMD64.fpRetLoc || loc == DARWIN_AARCH64.fpRetLoc
        fun isReturn(loc: Loc): Boolean = isIntReturn(loc) || isFpReturn(loc)
        fun isHeapBaseEntry(e: Expr): Boolean = e is Expr.Entry && isHeapBase(e.loc) && e.width == 8
        fun isThreadEntry(e: Expr): Boolean = e is Expr.Entry && isThread(e.loc) && e.width == 8
        fun isSpEntry(e: Expr): Boolean = e is Expr.Entry && isSp(e.loc) && e.width == 8
        fun intReturn(env: Map<Loc, Expr>): Expr? = env[LINUX_AMD64.intRetLoc] ?: env[DARWIN_AARCH64.intRetLoc]
        fun fpReturn(env: Map<Loc, Expr>): Expr? = env[LINUX_AMD64.fpRetLoc] ?: env[DARWIN_AARCH64.fpRetLoc]
        fun isFpRegName(name: String): Boolean =
            ((name.startsWith("xmm") || name.startsWith("ymm")) && name.length > 3 && name[3].isDigit()) ||
                (name.length >= 2 && name[0] in charArrayOf('v', 'd', 's', 'q') && name[1].isDigit())
    }
}
