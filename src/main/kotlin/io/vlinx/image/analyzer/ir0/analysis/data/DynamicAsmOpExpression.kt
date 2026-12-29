package io.vlinx.image.analyzer.ir0.analysis.data

import capstone.Capstone.CsInsn
import com.googlecode.aviator.AviatorEvaluator
import io.vlinx.image.analyzer.binfile.block.Block
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceFieldInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.data.instance.UnresolvedInstanceInfo
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream
import org.antlr.v4.runtime.Token
import org.apache.commons.codec.digest.DigestUtils
import kotlin.system.exitProcess


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/24
 */

enum class Location {
    TARGET, SOURCE
}

// 处理x86和ARM64汇编中的opStr
class DynamicAsmOpExpression(val opStr: String, val block: Block, val location: Location, val insn: CsInsn) {
    var value: Any? = null

    init {
        calc()
    }

    /**
     * 判断一个token是否是寄存器
     * ANTLR StatementLexer 只能识别 x86 寄存器为 REGISTER 类型,
     * ARM64 寄存器 (x0, w0, d0 等) 会被解析为 ID 类型,
     * 因此需要额外检查 analyzer 的寄存器列表
     */
    private fun isRegisterToken(token: Token): Boolean {
        if (token.type == StatementLexer.REGISTER) return true
        if (token.type != StatementLexer.ID) return false
        val text = token.text
        val analyzer = block.method.analyzer
        return analyzer.dataRegisters.contains(text) ||
                text == analyzer.biasRegister ||
                text == analyzer.tlabRegister ||
                text == analyzer.ipRegister ||
                text == analyzer.stackRegister ||
                analyzer.zeroRegisters.contains(text)
    }

    private fun arrayElementClassName(instanceInfo: InstanceInfo?): String {
        if (instanceInfo == null) return ""
        val descriptor = when (instanceInfo) {
            is ClassInstanceInfo -> instanceInfo.name
            else -> instanceInfo.className
        }
        return if (descriptor.startsWith("[")) descriptor.substring(1) else ""
    }

    /**
     * 把一个落在对象内部的堆地址还原成"某个静态数组的某个元素"。
     *
     * 静态数组在 native image 里是编译期就填好的镜像堆对象，读它的元素时
     * 指令算出来的地址落在对象中间，按对象起点是查不到的。这里反查它属于
     * 哪个数组、是第几个元素，还原成和普通数组读一样的 IR 形态，
     * 后面的代码生成就能按数组下标输出，而不是甩一个内部标记出来。
     *
     * 查不到就返回 null，由调用方保持原样 —— 宁可不还原，也不编一个下标。
     */
    private fun staticArrayElement(block: Block, offset: Long): InstanceFieldInfo? {
        val element = block.method.binaryFile.findArrayElementAt(offset) ?: return null
        // 只认基本类型数组。引用数组(典型的是 Integer.IntegerCache.cache 这种装箱缓存)
        // 认出来也只能写成 `缓存数组[179]`，读的人看不出那是数字 51；
        // 而且内容读不出来，声明只能瞎编一个 new T[n]。宁可不还原。
        if (!element.primitive) return null
        // fieldOffset 的既有约定是"相对对象起点的字节偏移"(ArrayItem 会减掉对象头
        // 再按元素宽度折成下标)，这里照这个约定给，不另起一套。
        val byteOffset = offset - element.instance.offset
        return InstanceFieldInfo(
            element.instance,
            byteOffset,
            arrayElementClassName(element.instance)
        )
    }

    private fun calc() {
        if (location == Location.SOURCE) {
            val nativeField = io.vlinx.image.analyzer.ir1.analysis.NativeInstanceFields.value(block.method, insn.address, opStr)
            if (nativeField != null) {
                this.value = nativeField
                return
            }
        }


        var paramSeq = 0

        var exprStr = this.opStr
        val params = HashMap<String, Any?>()

        var ptr = false
        if (exprStr.contains("ptr")) {
            ptr = true
        }

        val index = exprStr.indexOf('[')
        if (index >= 0) {
            // 前闭后开，取出[addr]中的addr
            exprStr = exprStr.substring(index + 1, exprStr.length - 1)
            // ARM64 内存访问 [xN+offset] 也视为指针
            if (!ptr) {
                ptr = true
            }
        }

        val tokens = parse(exprStr)
        if (tokens.isEmpty()) {
            throw AnalyzerException("Invalid expression: $exprStr")
        }

        var calcSp = false
        var calcHeap = false
        var calcField = false
        var ignore = false
        var multiParentInstances = false
        var parentInstanceInfo: InstanceInfo? = null

        if (location == Location.TARGET) {
            if (tokens.size == 2) {
                val token = tokens[0]
                if (isRegisterToken(token) && block.method.analyzer.dataRegisters.contains(token.text)) {
                    this.value = Register(token.text, block)
                    return
                }
            }
        }

        val exprItems = mutableListOf<Any?>()

        for (token in tokens) {
            if (token.type == StatementLexer.EOF) {
                break
            }

            exprItems.add(token.text)

            if (isRegisterToken(token)) {
                when (token.text) {
                    // ARM64 零寄存器: wzr (32-bit) / xzr (64-bit) 始终为 0
                    in block.method.analyzer.zeroRegisters -> {
                        exprItems.removeLast()
                        exprItems.add(0L)
                        params[token.text] = 0L
                    }

                    block.method.analyzer.ipRegister -> {
                        params[token.text] = block.ip
                    }

                    block.method.analyzer.stackRegister -> {
                        params[token.text] = 0
                        calcSp = true
                    }

                    block.method.analyzer.biasRegister -> {
                        params[token.text] = 0
                        calcHeap = true
                    }

                    block.method.analyzer.tlabRegister -> {
                        ignore = true
                        break
                    }

                    else -> {
                        // 展开寄存器的赋值
                        if (block.method.analyzer.dataRegisters.contains(token.text)) {
                            val reg = Register(token.text, block)
                            var knownArray: Any? = block.method.nativeArrayResult(insn.address, reg.toString())
                            val knownScalar = if (knownArray == null) (block.method.analyzer as? io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer)
                                ?.nativeLoopOperand(insn.address, token.text) else null
                            var rawValue = knownArray ?: knownScalar ?: block.getContainerValue(reg.toString())
                            (block.method.analyzer as? io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer)
                                ?.nativeArrayRegister(insn.address, reg.toString(), ptr && (rawValue == null || rawValue is UnresolvedInstanceInfo))
                                ?.let { rawValue = it; knownArray = it }
                            val stableRaw = if (knownScalar == null && knownArray == null)
                                (block.method.analyzer as? io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer)
                                    ?.preserveTypedLoopScalar(insn.address, token.text, rawValue) ?: rawValue
                                else rawValue
                            var value = if (stableRaw is io.vlinx.image.analyzer.ir0.variable.RetValue &&
                                stableRaw.arrayDescriptor != null) {
                                object : InstanceInfo(0, 0, stableRaw.arrayDescriptor!!) {
                                    override fun toString() = stableRaw.toString()
                                }
                            } else stableRaw
                            // 循环重分析模式下，仅展开"具体值"（实例、常量等），
                            // 不展开纯寄存器链的Expression和寄存器引用字符串，保持直接寄存器依赖关系。
                            // 但如果Expression包含栈变量引用(sp_XX)，说明是有意义的计算（如 sp_72+sp_96 = firstTerm+secondTerm），
                            // 应该展开而不是保持寄存器名，否则跨block的栈变量数据流会丢失。
                            // 额外条件1：如果寄存器的containerValue是一个Variable（栈变量），且该栈变量
                            // 已在当前block的重分析过程中被写入（dirty），则不展开，保持寄存器引用。
                            // 这解决了先读后写模式（如 mov esi,[rsp+0x60]; mov [rsp+0x60],r10d; mov r10d,esi）
                            // 中寄存器保存旧值但栈变量已被更新的问题。
                            // 额外条件2：如果寄存器已在当前block的重分析过程中被赋值（在reprocessingAssignedRegisters中），
                            // 则不展开，直接使用寄存器名。这避免了同一block内后续指令引用一个刚被赋值的寄存器时
                            // 重新展开其表达式（如 addsd xmm5,xmm1 → xmm5=xmm5+sp_24 后，
                            // movapd xmm6,xmm5 应得到 xmm6=xmm5 而非 xmm6=xmm5+sp_24）。
                            var shouldSkipExpand = knownArray == null && knownScalar == null && block.loopReprocessing && value != null &&
                                    ((value is Expression && !value.toString().contains("sp_")) ||
                                     (value is String && block.method.analyzer.dataRegisters.contains(value.toString())) ||
                                     (value is Variable && block.reprocessingDirtyStackVars.contains(value.toString())) ||
                                     block.reprocessingAssignedRegisters.contains(reg.toString()))
                            if (shouldSkipExpand && value is InstanceInfo && value.className.startsWith("[")) {
                                val descriptor = value.className
                                value = object : InstanceInfo(0, 0, descriptor) {
                                    override fun toString() = reg.toString()
                                }
                                shouldSkipExpand = false
                            }
                            // 表达式复杂度保护：若展开的值字符串过长（>80字符），或已累积的表达式项的总字符串超过200字符，
                            // 则不展开，使用寄存器名作为符号引用。避免LongToString等复杂内联方法导致的指数级爆炸。
                            val isTooComplex = knownScalar == null && value != null && (
                                value.toString().length > 80 ||
                                exprItems.sumOf { it.toString().length } > 200
                            )
                            if (value != null && !shouldSkipExpand && !isTooComplex) {
                                // 正常展开
                                exprItems.removeLast()
                                exprItems.add(value)

                                if (value is InstanceInfo && calcArithSymbols(tokens) > 0) {
                                    calcField = true
                                    params["x" + DigestUtils.md5Hex(value.toString())] = 0
                                    if (parentInstanceInfo != null) {
                                        multiParentInstances = true
                                    } else {
                                        parentInstanceInfo = value
                                    }
                                }
                            } else {
                                // 寄存器值未知（如循环体中已清除的循环变量寄存器），
                                // 或循环重分析模式下需保持直接寄存器依赖，
                                // 使用规范化的顶层寄存器名（如 edi → rdi），保持与AssignInsn变量名一致
                                exprItems.removeLast()
                                exprItems.add(reg.toString())
                            }
                        } else {
                            throw AnalyzerException("Unknown register: ${token.text}")
                        }
                    }
                }
            }
        }

        if (ignore) {
            this.value = Ignore(exprItems, block)
            return
        }

        if (exprItems.isEmpty()) {
            Logger.ERROR("Can't pass this situation")
            exitProcess(1)
        }

        if (exprItems.size == 1) {
            this.value = exprItems.first()
            return
        }

        var expr = ""
        for (item in exprItems) {
            // 只要包含一项ignore，就整体ignore
            if (item.toString().contains("ignore_vlx_@")) {
                ignore = true
            }

            expr += if (item is InstanceInfo) {
                "x" + DigestUtils.md5Hex(item.toString())
            } else {
                item.toString()
            }
        }

        if (ignore) {
            this.value = Ignore(exprItems, block)
            return
        }

        // 快速路径：若expr包含无法常量折叠的引用（unresolved@或长度>150），
        // 跳过AviatorEvaluator直接生成UnresolvedInstanceInfo以避免昂贵的表达式解析。
        val exprTooComplex = expr.contains("unresolved@") || expr.length > 150

        if (calcField) {
            if (multiParentInstances || parentInstanceInfo == null) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
                return
            }
            val elementClassName = arrayElementClassName(parentInstanceInfo)
            if (exprTooComplex) {
                this.value = InstanceFieldInfo(parentInstanceInfo, UnresolvedInstanceInfo(exprItems, insn), elementClassName)
                return
            }
            try {
                val result = AviatorEvaluator.compile(expr).execute(params).toString()
                val offset = NumberUtils.toLong(result)
                if (offset == 0L) {
                    this.value = parentInstanceInfo
                } else {
                    this.value = InstanceFieldInfo(parentInstanceInfo, offset, elementClassName)
                }
            } catch (t: Throwable) {
                // 尝试检测数组元素访问模式: [arrayBase + index * scale + headerOffset]
                // 当 parentInstanceInfo 是数组类型且表达式中有未解析的符号寄存器时,
                // 提取符号索引而不是生成 UnresolvedInstanceInfo
                val isArrayType = elementClassName.isNotBlank()
                if (isArrayType) {
                    // 从 exprItems 中提取符号部分 (非 InstanceInfo、非运算符、非数字的项)
                    val symbolics = exprItems.filter { item ->
                        item !is InstanceInfo && item.toString().let { s ->
                            s != "+" && s != "-" && s != "*" && !s.matches(Regex("-?\\d+"))
                                && !s.matches(Regex("0x[0-9a-fA-F]+"))
                        }
                    }
                    if (symbolics.size == 1) {
                        // 单个符号寄存器 = 数组元素索引
                        val indexExpr = symbolics.first().toString()
                        this.value = InstanceFieldInfo(parentInstanceInfo, indexExpr, elementClassName)
                    } else {
                        this.value = InstanceFieldInfo(parentInstanceInfo, UnresolvedInstanceInfo(exprItems, insn), elementClassName)
                    }
                } else {
                    this.value = InstanceFieldInfo(parentInstanceInfo, UnresolvedInstanceInfo(exprItems, insn), elementClassName)
                }
            }
        } else if (calcHeap) {
            if (exprTooComplex) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
                return
            }
            // r14 + 0xfff  这种形式
            if (calcArithSymbols(tokens) == 1) {
                try {
                    val result = AviatorEvaluator.compile(expr).execute(params).toString()
                    val offset = NumberUtils.toLong(result)
                    val value = block.method.binaryFile.getInstanceFromHeap(offset)?.value
                    if (value == null) {
                        // 地址不是对象起点时，getInstanceFromHeap 什么也查不到。
                        // 读静态数组元素就是这种形态(数据区起点 + 下标*宽度)，
                        // 直接降级成 ignore_vlx_ 等于把这次读取丢掉，
                        // 所以先反查它落在哪个数组的第几个元素。
                        this.value = staticArrayElement(block, offset) ?: Ignore("heap@$offset", block)
                    } else {
                        this.value = value
                    }
                } catch (t: Throwable) {
                    this.value = UnresolvedInstanceInfo(exprItems, insn)
                }
            } else if (calcArithSymbols(tokens) > 1) {
                // 假设最后一个数值为 field 的偏移。
                // 这里只能**看**，不能改 exprItems —— 下面几条路都可能走不通，
                // 走不通时要按原样保留整个表达式。原来的写法用 removeLast() 就地把
                // 末尾两项摘掉了，一旦后面抛异常，兜底的 UnresolvedInstanceInfo 拿到的
                // 是被摘残的表达式，地址里的基址偏移凭空消失
                // (实测 `[r14 + rdi*4 + 0x267d18]` 变成 `[r14, +, rdi, *, 4]`,
                //  静态数组是哪一个再也认不出来)。
                if (exprItems.size < 2) {
                    this.value = UnresolvedInstanceInfo(exprItems, insn)
                    return
                }
                val lastItem = exprItems[exprItems.size - 1]
                val headItems = ArrayList(exprItems.subList(0, exprItems.size - 2))

                try {
                    val result = AviatorEvaluator.compile(expr).execute(params).toString()
                    val offset = NumberUtils.toLong(result)
                    val value = block.method.binaryFile.getInstanceFromHeap(offset)?.value
                    if (value == null) {
                        this.value = Ignore("heap@${headItems}", block)
                        return
                    }

                    val instanceInfo = value as InstanceInfo
                    this.value = InstanceFieldInfo(instanceInfo, lastItem!!, arrayElementClassName(instanceInfo))
                } catch (t: Throwable) {
                    this.value = UnresolvedInstanceInfo(exprItems, insn)
                }
            }
        } else if (calcSp) {
            if (exprTooComplex) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
                return
            }
            try {
                val result = AviatorEvaluator.compile(expr).execute(params).toString()
                val offset = NumberUtils.toLong(result)
                this.value = Variable(offset.toString(), block)
            } catch (t: Throwable) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
            }

        } else {
            if (exprTooComplex) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
                return
            }
            try {
                val result = AviatorEvaluator.compile(expr).execute(params).toString()
                this.value = NumberUtils.toNumber(result)
                if (ptr) {
                    this.value = Memory(this.value as Long, block)
                }
            } catch (t: Throwable) {
                this.value = UnresolvedInstanceInfo(exprItems, insn)
            }
        }
    }

    private fun parse(expr: String): List<Token> {
        val lexer = StatementLexer(CharStreams.fromString(expr))
        lexer.removeErrorListeners()
        val stream = CommonTokenStream(lexer)
        stream.fill()
        return stream.tokens
    }

    private fun calcArithSymbols(tokens: List<Token>): Int {

        var count = 0

        for (token in tokens) {
            if (token.type == StatementLexer.ADD || token.type == StatementLexer.SUB) {
                count++
            }
        }

        return count

    }
}
