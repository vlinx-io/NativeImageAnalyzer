package io.vlinx.image.analyzer

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.logging.Logger

/**
 * 解码 GraalVM native image 的异常处理器入口，还原出 catch 子句。
 *
 * [ExceptionRegionAnalyzer] 从 SVM 元数据里拿到的是"受保护地址区间 → 处理器地址"，
 * 只说明"这段代码抛异常时跳到哪儿"，并不包含 catch 声明的异常类型，
 * 也不指出真正的 catch 体在哪里。这两样都编码在处理器入口的机器码里。
 *
 * GraalVM 生成的处理器入口是一段固定形状的类型分派代码。以一个实测样本为例：
 *
 * ```
 *   mov edi, dword ptr [rax]   ; rax 是被捕获的异常对象，取它的类型头 (DynamicHub 压缩指针)
 *   shr edi, 5                 ; 解压
 *   cmp edi, 0x3c58e           ; 与 catch 声明的异常类型 ID 比较
 *   je  0x100001030            ; 匹配 → 跳进这个 catch 的代码体
 *   jmp 0x10000147b            ; 都不匹配 → 继续向外抛
 * ```
 *
 * 一个 try 配多个 catch 时，同一个入口里会串起多次比较；编译器对最后一个 catch
 * 会反过来写成"不匹配就跳走"，代码体直接跟在后面：
 *
 * ```
 *   cmp edi, 0x3c0be
 *   je  0x1000011b6            ; 第一个 catch 的代码体
 *   cmp edi, 0x3c0da
 *   jne 0x1000012b3            ; 都不匹配 → 继续向外抛
 *   ...                        ; 紧随其后的就是第二个 catch 的代码体
 * ```
 *
 * 比较用的立即数是 `压缩hub指针 >> 5`，即 [io.vlinx.image.analyzer.binfile.BinaryFile]
 * 中 `resolveClassNameFromHubCheckValue` 所说的"对象头检查常量"，可以直接换回类名。
 *
 * @author vlinx <vlinx@vlinx.io>
 */
object ExceptionHandlerDecoder {

    /** 条件跳转助记符：形如 je/jne 的相等性判断，类型分派只会用到这两种。 */
    private const val JUMP_IF_EQUAL = "je"
    private const val JUMP_IF_NOT_EQUAL = "jne"

    /**
     * 一条 catch 子句。
     *
     * @param hubCheckValue 机器码里与异常对象类型头比较的常量
     * @param exceptionType 由 hubCheckValue 反查出的异常类名，查不到时为 null
     * @param bodyAddr 该 catch 代码体的入口地址
     */
    data class CatchClause(
        val hubCheckValue: Long,
        val exceptionType: String?,
        val bodyAddr: Long
    )

    /**
     * 一个处理器入口的解码结果。
     *
     * @param handlerAddr 处理器入口地址（[ExceptionRegionAnalyzer.ExceptionRegion.handlerAddr]）
     * @param clauses 按机器码里出现的先后顺序排列的 catch 子句
     */
    data class DecodedHandler(
        val handlerAddr: Long,
        val clauses: List<CatchClause>
    )

    /** 从处理器入口向后最多解析多少条指令。类型分派段很短，超出说明形状不符合预期。 */
    private const val MAX_SCANNED_INSNS = 32

    /**
     * 解码一个处理器入口。
     *
     * @return 解析出至少一条 catch 子句时返回结果，否则返回 null（形状不符合预期，
     *         调用方应当退回到不依赖此信息的路径，而不是猜）
     */
    fun decode(method: Method, handlerAddr: Long): DecodedHandler? {
        val startIndex = method.getIndexOfAsmInsn(handlerAddr)
        if (startIndex < 0) {
            Logger.DEBUG("Exception handler 0x${handlerAddr.toString(16)} has no disassembly, skipped")
            return null
        }

        val clauses = mutableListOf<CatchClause>()
        var pendingHubCheckValue: Long? = null

        for (offset in 0 until MAX_SCANNED_INSNS) {
            val insn = method.getAsmInsnByIndex(startIndex + offset) ?: break
            val mnemonic = insn.mnemonic

            // 对齐填充，跳过即可
            if (mnemonic == "nop") continue

            if (mnemonic == "cmp") {
                pendingHubCheckValue = parseCompareImmediate(insn.opStr)
                continue
            }

            if (mnemonic == JUMP_IF_EQUAL) {
                val hubCheckValue = pendingHubCheckValue
                pendingHubCheckValue = null
                if (hubCheckValue == null) continue
                // 相等则进入该 catch 的代码体
                val bodyAddr = parseJumpTarget(insn.opStr) ?: continue
                clauses.add(buildClause(method, hubCheckValue, bodyAddr))
                continue
            }

            if (mnemonic == JUMP_IF_NOT_EQUAL) {
                val hubCheckValue = pendingHubCheckValue
                pendingHubCheckValue = null
                if (hubCheckValue == null) continue
                // 不相等则跳去继续向外抛，代码体是紧随其后的那条指令
                val bodyInsn = method.getAsmInsnByIndex(startIndex + offset + 1) ?: continue
                clauses.add(buildClause(method, hubCheckValue, bodyInsn.address))
                // 这是最后一个 catch，后面已经是代码体本身，不再往下扫
                break
            }

            // 无条件跳转表示类型分派结束（都不匹配，继续向外抛）
            if (mnemonic == "jmp") break
        }

        if (clauses.isEmpty()) {
            Logger.DEBUG("Exception handler 0x${handlerAddr.toString(16)} did not match the type-dispatch shape")
            return null
        }

        for (clause in clauses) {
            Logger.DEBUG(
                "  catch ${clause.exceptionType ?: "hub#${clause.hubCheckValue}"}" +
                    " -> body 0x${clause.bodyAddr.toString(16)}"
            )
        }
        return DecodedHandler(handlerAddr, clauses)
    }

    private fun buildClause(method: Method, hubCheckValue: Long, bodyAddr: Long): CatchClause {
        val exceptionType = runCatching {
            method.binaryFile.resolveClassNameFromHubCheckValue(hubCheckValue)
        }.getOrNull()
        return CatchClause(hubCheckValue, exceptionType, bodyAddr)
    }

    /**
     * 从 `cmp` 的操作数里取出被比较的立即数，例如 `edi, 0x3c58e` → 0x3c58e。
     *
     * 只接受"寄存器与立即数比较"这一种形状；与内存操作数比较的 cmp 不是类型分派。
     */
    private fun parseCompareImmediate(opStr: String): Long? {
        val parts = opStr.split(',').map { it.trim() }
        if (parts.size != 2) return null
        if (parts[0].contains('[')) return null
        return parseNumber(parts[1])
    }

    /** 从跳转指令的操作数里取出目标地址，例如 `0x100001030`。 */
    private fun parseJumpTarget(opStr: String): Long? = parseNumber(opStr.trim())

    private fun parseNumber(text: String): Long? {
        if (text.startsWith("0x")) return text.removePrefix("0x").toLongOrNull(16)
        if (text.startsWith("-0x")) return text.removePrefix("-0x").toLongOrNull(16)?.unaryMinus()
        return text.toLongOrNull()
    }
}
