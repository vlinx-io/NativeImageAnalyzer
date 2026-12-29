package io.vlinx.image.analyzer.binfile.block

import capstone.Capstone.CsInsn
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.AppOptions
import io.vlinx.image.analyzer.ir0.analysis.Expression
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.comm.Caches
import io.vlinx.image.analyzer.comm.Client
import io.vlinx.image.analyzer.ir0.variable.Parameter
import io.vlinx.image.analyzer.ir0.variable.RetValue
import io.vlinx.image.analyzer.ir0.variable.Variable
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir0.analysis.Route
import io.vlinx.image.analyzer.ir0.analysis.data.Container
import io.vlinx.image.analyzer.ir0.insn.*
import io.vlinx.image.analyzer.ir0.operand.*
import io.vlinx.image.analyzer.ir0.visitor.AssignVisitor
import io.vlinx.image.analyzer.ir0.visitor.VariableVisitor
import io.vlinx.image.analyzer.ir1.stmt.IR1Stmt
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.parser.statement.StatementParser
import io.vlinx.image.analyzer.util.ExceptionUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream
import java.util.Collections


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2022-08-25
 * @version 1.0.0
 */

open class Block(val method: Method, val addr: Long) {

    // 每个block有自己的变量表，从父block传入, varMap仅是暂时时的
    private val varMap = HashMap<Variable, Any?>()
    private val inputVarMaps = LinkedHashSet<HashMap<Variable, Any?>>()

    private val containerValues = HashMap<String, Any?>()

    /**
     * **本块内**每个容器(寄存器/栈槽)的值最后一次被写入时的位置。
     *
     * 用来判断"栈槽里记着的那个寄存器名，现在还指着当初存进去的值吗"。
     * 存进去之后寄存器又被写过，这个名字就不再代表那个值了。
     *
     * 只记本块自己写的，不跟着 [setContainerValues] 从前驱继承 —— 块与块之间
     * 地址的先后不等于执行的先后(循环里回边一走，地址小的反而在后面)，
     * 跨块比地址会得出错的结论。
     */
    private val localDefIps = HashMap<String, Long>()

    var insns = ArrayList<IR0Insn>()

    // One machine instruction may lower to several ordered scalar assignments.
    private val stmts = LinkedHashMap<Pair<Long, Int>, IR1Stmt>()
    var ip: Long = 0L
    var removable = false

    //    var encounterExit = false
    var asmIndex = 0

    val diffVariables = HashSet<Variable>()

    var terminal = false

    /**
     * 循环体重新分析标记：为true时，DynamicAsmOpExpression不展开寄存器的Expression值，
     * 只展开简单常量值（如 Long, InstanceInfo 等），保持直接的寄存器依赖关系。
     * 这样 mov r8d, edi 生成 r8 = rdi（而非 r8 = rdi+rdx），保证反向活性分析的正确性。
     */
    var loopReprocessing = false

    /**
     * 在循环体重新分析过程中，记录已被写入的栈变量名（如 "sp_96"）。
     * 当同一block内先读后写某栈变量时（如 mov esi,[rsp+0x60]; ... ; mov [rsp+0x60],r10d），
     * 后续通过寄存器间接读取该栈变量值时（如 mov r10d,esi → esi=sp_96），
     * 不应将sp_96展开为已更新的containerValue，否则会得到更新后的值而非保存时的值。
     */
    val reprocessingDirtyStackVars = HashSet<String>()

    /**
     * 在循环体重新分析过程中，记录已被赋值的寄存器名（如 "xmm5"）。
     * 当同一block内先对某寄存器赋值（如 addsd xmm5, xmm1 → xmm5 = xmm5+sp_24），
     * 后续指令引用该寄存器时（如 movapd xmm6, xmm5），不应再次展开xmm5的表达式，
     * 而应直接使用寄存器名"xmm5"，因为该寄存器已在当前block中被计算。
     */
    val reprocessingAssignedRegisters = HashSet<String>()

    /**
     * 标记此block是否位于循环体内。
     * 循环体内的寄存器赋值不应被消除，因为它们在下一次迭代中会被使用。
     */
    var inLoop = false

    // 变量定义的地址
    val varDefinedAddr = HashMap<String, Long>()

    fun blockName(): String {
        return "loc_0x${this.addr.toString(16)}"
    }

    override fun toString(): String {
        return blockName()
    }

    fun getIR1(breif: Boolean): String {
        val builder = StringBuilder()
        this.stmts.values.filter { !it.removable }.forEach {
            if (breif) {
                builder.appendLine(it.brief())
            } else {
                builder.appendLine(it)
            }
        }
        return builder.toString()
    }

    fun getIR0(brief: Boolean, showRemovable: Boolean): String {
        val builder = StringBuilder()
        if (!brief) {
            builder.appendLine(blockName() + ":")
        }

        this.insns.forEach {
            val str = if (brief) {
                it.brief()
            } else {
                it.toString()
            }
            if (!it.removable || showRemovable) builder.appendLine("$str")
        }
        return builder.toString()
    }


    fun setVariableValues(block: Block) {
        if (block != this) {
            this.varMap.putAll(block.varMap)
        }
    }

    override fun equals(other: Any?): Boolean {
        if (other !is Block) {
            return false
        }

        return other.addr == this.addr
    }


    private fun applyResult(insn: CallInsn, result: Map<String, Any?>): Boolean {
        val target = result["target"].toString().split(":")
        if (target[0] == "NOT FOUND") {
            return false
        }
        // methodName中包含了参数信息，例如：java.io.PrintStream.print(int)
        insn.targetMethodName = target[0]
        insn.retValue.type = target[1]
        insn.distance = result["distance"].toString().toDouble()
        insn.lookupTime = result["time"].toString().toDouble().toInt()
        insn.static = result["static"].toString().toBoolean()

        if (insn.distance > Constants.METHOD_LOOKUP_DISTANCE_THRESHOLD) {
            return false
        }

        return true
    }

    private fun lookupInstance(insn: CallInsn, targetMethod: Method): Boolean {
        try {
            val clazz = if (insn.targetInstance is ClassInstanceInfo) {
                (insn.targetInstance as ClassInstanceInfo).name
            } else {
                insn.targetInstance!!.className
            }

            val result = Client.lookupMethodName(targetMethod, clazz)
            val flag = applyResult(insn, result!!)
            if (flag) {
                Caches.methodNames[insn.target] = result
            }
            return flag
        } catch (t: Throwable) {
            Logger.ERROR("LookupInstance error", ExceptionUtils.getExceptionInfo(t))
            return false
        }
    }

    private fun lookupStatic(insn: CallInsn, targetMethod: Method): Boolean {
        try {
            val result = Client.lookupMethodName(targetMethod, "", true)
            val flag = applyResult(insn, result!!)
            if (flag) {
                Caches.methodNames[insn.target] = result
            }
            return flag
        } catch (e: java.lang.Exception) {
            Logger.ERROR(e)
            return false
        }
    }

    private fun applyRegParameter(call: CallInsn, reg: String, float: Boolean) {
        val parameter = Parameter(this.parseOperand(reg), this)
        call.paramMap[parameter] = createVariable(parseOperand(reg)).calcImmediate(float)
    }

    private fun applyStackParameter(call: CallInsn, index: Int, float: Boolean) {
        val position = 8 * index
        val opStr = "qword ptr [${this.method.analyzer.stackRegister} + 0x${position.toString(16)}]"
        val parameter = Parameter(this.parseOperand(opStr), this)
        call.paramMap[parameter] = createVariable(parseOperand(opStr)).calcImmediate(float)
    }

    /**
     * 通过分析目标方法（callee）的参数使用情况，推断调用参数
     * 不依赖 lookup 服务，纯粹通过反汇编分析实现
     *
     * 策略：
     * 1. 优先尝试分析callee来确定参数个数
     * 2. 如果callee分析失败或无结果，则使用caller侧启发式方法：
     *    扫描当前block中call之前被赋值的参数寄存器，将其作为参数
     */
    fun analyzeCalleeAndApplyParams(call: CallInsn): Boolean {
        val targetAddr = call.target
        if (targetAddr <= 0) return applyCallerSideParams(call)

        val prepared = method.binaryFile.methods[targetAddr]
        if (prepared?.explicitNativeParameters == true &&
            prepared.entryParameterTypes.values.all { it in setOf("int", "long", "float", "double") } &&
            method.binaryFile is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) {
            val flow = io.vlinx.image.analyzer.ir1.analysis.NativeStaticInitialization.graph(prepared)
            val slots = flow?.let { io.vlinx.image.analyzer.ir1.analysis.NativeCallSlots.arguments(it, prepared.entryParameterTypes) }
            if (slots != null) {
                val stackValues = collectStackArgs(call, prepared).associate { (operand, value) ->
                    io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.stack(operand)?.offset to value
                }
                val values = slots.keys.map { operand ->
                    val stack = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.stack(operand)
                    if (stack != null) stackValues[stack.offset] else getContainerValue(operand)
                }
                if (values.all { it != null }) {
                    call.paramMap.clear()
                    slots.entries.forEachIndexed { index, (operand, type) ->
                        val parameter = Parameter(parseOperand(operand), this)
                        parameter.type = type
                        call.paramMap[parameter] = values[index]
                    }
                    call.static = true
                    call.explicitNativeArguments = true
                    return true
                }
            }
        }

        // 防止递归分析
        if (Caches.analyzingMethods.contains(targetAddr)) return applyCallerSideParams(call)

        try {
            // 检查缓存
            val cachedParams = Caches.calleeParams[targetAddr]
            if (cachedParams != null) {
                applyCalleeParams(call, cachedParams)
                if (call.paramMap.isEmpty()) {
                    // callee 缓存了空参数列表，回退到 caller 侧启发式
                    return applyCallerSideParams(call, this.method.binaryFile.getMethod(targetAddr, false))
                }
                return cachedParams.isNotEmpty()
            }

            Caches.analyzingMethods.add(targetAddr)

            // 获取目标方法并分析（不递归分析其内部的call）
            val targetMethod = this.method.binaryFile.getMethod(targetAddr, false)
            if (targetMethod == null) {
                return applyCallerSideParams(call)
            }
            targetMethod.analyzeWithoutCall()

            // 获取目标方法识别出的参数，按调用约定排序
            val sortedParams = targetMethod.getSortedParameters()
            val paramRegs = sortedParams.map { it.location.toString() }

            // 缓存结果
            Caches.calleeParams[targetAddr] = paramRegs

            if (paramRegs.isNotEmpty()) {
                // callee分析成功
                applyCalleeParams(call, paramRegs)
                return true
            } else {
                // callee分析未检测到参数，回退到caller侧启发式
                return applyCallerSideParams(call, targetMethod)
            }
        } catch (e: Exception) {
            // callee分析出错，回退到caller侧启发式
            return applyCallerSideParams(call)
        } finally {
            Caches.analyzingMethods.remove(targetAddr)
        }
    }

    /**
     * Caller侧启发式参数检测：
     * 从当前block的containerValues中获取参数寄存器的值，
     * 按调用约定顺序取有效值的寄存器作为参数。
     *
     * 改进: 不再遇到第一个空寄存器就放弃所有后续参数。
     * 原因: 在 TLAB 分配模式中 (字符串拼接等)，中间的 call 返回值会覆盖 x0，
     * 导致某些中间寄存器暂时为空或持有 RetValue。但更高索引的寄存器可能仍然
     * 持有有效的参数值。
     *
     * 策略:
     * 1. 优先用 callee 分析的参数数量作为 hint
     * 2. 如果寄存器值是 RetValue (调用返回值占位符)，跳过它但不中断收集
     * 3. 最多允许 1 个空隙（gap），超过则停止
     */
    /**
     * 上一次调用之后，这个块里有没有往 [reg] 写过。
     *
     * 传参寄存器都是 caller-saved，任何一次调用都会把它们打掉，所以只有"上次调用之后"
     * 的写入才可能是这次调用的实参。写在更早的地方，值早就没了，算进来就是凭空多一个参数。
     */
    private fun writtenSinceLastCall(reg: String): Boolean {
        val top = (parseOperand(reg) as? RegOperand)?.topReg ?: return false
        for (i in insns.indices.reversed()) {
            val insn = insns[i]
            if (insn is CallInsn) return false
            if (insn is AssignInsn &&
                runCatching { (parseOperand(insn.variable.toString()) as? RegOperand)?.topReg }.getOrNull() == top
            ) return true
        }
        return false
    }

    /**
     * 调用点上走栈的实参：第 k 个(从 1 数)放在 [rsp + 8k]，8 字节一格，连续排列。
     *
     * x86 没有"往内存写 64 位立即数"的指令，8 字节常量会拆成两个 dword 写到 8k 和 8k+4。
     * 拆开的两半合起来是 long 还是 double，二进制里也有证据：被调方法读这个槽用的是
     * 浮点搬运(movsd/vmovsd)还是整数搬运。调用约定给的是槽位，不是声明顺序 ——
     * 声明里整型和浮点交错的方法，还原出来只能按"寄存器整型、寄存器浮点、栈"分组排。
     */
    private fun collectStackArgs(call: CallInsn, targetMethod: Method?): List<Pair<String, Any>> {
        // 栈上有很多东西长得跟出参一样(spill 到 sp_16/sp_24 的 PrintStream 引用之类)。
        // 一个槽是不是实参，看被调方法读不读它：读了才是。被调方法不明就不收
        // (hello 实测：把 spill 当成 println 的实参，整个 main 输出成空)。
        if (targetMethod == null) return emptyList()
        val slotValues = HashMap<Long, Any>()
        for (i in insns.indices.reversed()) {
            val insn = insns[i]
            if (insn === call) continue
            if (insn is CallInsn) break
            if (insn !is AssignInsn) continue
            val m = Regex("""^sp_(\d+)$""").find(insn.variable.toString()) ?: continue
            val value = insn.value ?: continue
            slotValues.putIfAbsent(m.groupValues[1].toLong(), value)
        }
        val args = ArrayList<Pair<String, Any>>()
        var k = 1
        while (k <= 64) {
            val offset = 8L * k
            val low = slotValues[offset] ?: break
            if (!calleeReadsSlot(targetMethod, k, sseOnly = false)) break
            val high = slotValues[offset + 4]
            val opStr = "qword ptr [${method.analyzer.stackRegister} + 0x${offset.toString(16)}]"
            if (high != null) {
                val lowBits = runCatching { NumberUtils.toLong(low.toString()) and 0xffffffffL }.getOrNull()
                val highBits = runCatching { NumberUtils.toLong(high.toString()) and 0xffffffffL }.getOrNull()
                if (lowBits == null || highBits == null) break
                val bits = (highBits shl 32) or lowBits
                val asDouble = calleeReadsSlot(targetMethod, k, sseOnly = true)
                args.add(opStr to (if (asDouble) java.lang.Double.longBitsToDouble(bits) else bits))
            } else {
                args.add(opStr to low)
            }
            k++
        }
        return args
    }

    /**
     * 被调方法有没有把 [reg] 当输入读。按地址顺序看它的指令：
     * - 第一次碰到这个寄存器，是源操作数(含内存地址里用到)或读改写就是读；
     *   清零、转换、纯装载这类只写不读的就不是实参；
     * - 先碰到 call，说明值原样交给了下一层(multi_double 把 xmm0 直接传给 println)，
     *   由那一层决定；调用之后浮点寄存器全是 caller-saved，再往下看没意义；
     * - 碰到 ret/jmp 都没见到它，就不是。
     * 看不清(间接调用、被调方没有反汇编)一律按"不是"处理，宁缺勿错。
     */
    private fun calleeReadsRegister(callee: Method, reg: String, depth: Int = 0, visited: MutableSet<Long> = HashSet()): Boolean {
        if (depth > 3 || !visited.add(callee.addr)) return false
        val digits = reg.dropWhile { !it.isDigit() }
        val names = if (reg.startsWith("xmm") || reg.startsWith("ymm")) setOf("xmm$digits", "ymm$digits", "zmm$digits") else setOf(reg)
        val token = Regex("[A-Za-z0-9_]+")
        val insns = (0 until callee.getAsmInsnsSize()).mapNotNull { callee.getAsmInsnByIndex(it) }.sortedBy { it.address }
        for (insn in insns) {
            val m = insn.mnemonic.lowercase()
            val ops = insn.opStr
            if (token.findAll(ops).any { it.value in names }) {
                val dest = ops.substringBefore(',').trim()
                if (dest !in names) return true
                if (m.contains("xor") || m.startsWith("cvt") || m.startsWith("vcvt") || m.startsWith("movi")) return false
                val sources = ops.substringAfter(',', "")
                return token.findAll(sources).any { it.value in names }
            }
            if (m == "call" || m == "bl") {
                val target = ops.trim().takeIf { it.startsWith("0x") }?.removePrefix("0x")?.toLongOrNull(16) ?: return false
                val nested = method.binaryFile.getMethod(target, false) ?: return false
                return nested.getAsmInsnsSize() > 0 && calleeReadsRegister(nested, reg, depth + 1, visited)
            }
            if (m == "ret" || m == "jmp" || m == "b") return false
        }
        return false
    }

    /** 被调方法有没有读第 [slot] 个栈实参；[sseOnly] 时只认浮点搬运指令。 */
    private fun calleeReadsSlot(callee: Method, slot: Int, sseOnly: Boolean): Boolean {
        // 栈帧大小从镜像的 CodeInfo 里读(编译器为栈遍历记录的 totalFrameSize，含返回地址)。
        // 没记录就不认：此前一律按 0 算，把被调方法自己的溢出槽当成了实参，多认少认都有。
        val frame = method.binaryFile.svmMapping().getTotalFrameSize(callee.addr) ?: return false
        val offset = frame + 8L * slot
        val pattern = Regex("""\[${Regex.escape(method.analyzer.stackRegister)}\s*\+\s*(0x[0-9a-fA-F]+|\d+)\]""")
        for (i in 0 until callee.getAsmInsnsSize()) {
            val insn = callee.getAsmInsnByIndex(i) ?: continue
            // 碰过这个槽的任何指令都算读(算术指令可以直接拿内存操作数)；
            // 是不是浮点，看另一侧操作数是不是向量寄存器(向量装载一次读两个 double)。
            val float = insn.opStr.contains("xmm") || insn.opStr.contains("ymm")
            if (sseOnly && !float) continue
            val m = pattern.find(insn.opStr) ?: continue
            val found = runCatching { NumberUtils.toLong(m.groupValues[1]) }.getOrNull() ?: continue
            if (found == offset) return true
        }
        return false
    }

    private fun applyCallerSideParams(call: CallInsn, targetMethod: Method? = null): Boolean {
        val analyzer = this.method.analyzer
        val paramRegList = analyzer.paramRegisters.take(analyzer.regParamsSize)

        // 收集每个参数寄存器当前持有的值（允许空隙）
        val regValues = mutableListOf<Pair<String, Any?>>()
        var gapCount = 0
        val maxGaps = 1  // 最多允许1个空隙

        for (reg in paramRegList) {
            // 值算不出来(循环携带、被清空)但这个块里确实往它写过，那它就是实参：
            // 调用约定不看值知不知道。用寄存器名做符号值，跟循环重分析时的做法一致。
            // 不这样，`mov edi, ecx; call Integer.toString` 里 ecx 未知就变成 toString()。
            val value: Any? = getContainerValue(reg) ?: if (writtenSinceLastCall(reg)) reg else null
            if (value != null) {
                regValues.add(reg to value)
                gapCount = 0  // 重置空隙计数
            } else {
                gapCount++
                if (gapCount > maxGaps) break
                // 记录空隙（null），后续处理
                regValues.add(reg to null)
            }
        }

        // 移除末尾的 null 值
        while (regValues.isNotEmpty() && regValues.last().second == null) {
            regValues.removeAt(regValues.size - 1)
        }
        // 浮点实参走 xmm0–7，跟整数寄存器并列。原来只看整数寄存器，浮点实参整个丢掉
        // (doubledata 的拼接助手少了两个 double，parameter 的浮点调用全空)。
        // 浮点没有"空隙"一说：遇到第一个没值的就停。
        // 浮点寄存器里有值不等于是实参：TLAB 清零用的零向量也在 xmm0 里(retirement 的
        // new Scanner 实测多出一个 0)。要被调方法确实把它当输入读了才算。
        for (reg in analyzer.floatRegisters.take(analyzer.regFloatParamsSize)) {
            val value: Any? = getContainerValue(reg) ?: if (writtenSinceLastCall(reg)) reg else null
            if (value == null) break
            if (targetMethod == null || !calleeReadsRegister(targetMethod, reg)) break
            regValues.add(reg to value)
        }
        // 寄存器放不下的走栈，见 collectStackArgs
        for ((slot, value) in collectStackArgs(call, targetMethod)) regValues.add(slot to value)

        // 过滤掉 null 值，只保留有值的寄存器
        val validRegValues = regValues.filter { it.second != null }.map { it.first to it.second!! }

        if (validRegValues.isEmpty()) return false

        // 去重：如果高索引寄存器的值和低索引寄存器相同，说明是中间值
        val seenValues = LinkedHashMap<String, Pair<String, Any>>()
        val effectiveParams = mutableListOf<Pair<String, Any>>()

        for ((reg, value) in validRegValues) {
            val valueStr = value.toString()
            // RetValue 是有效参数：当 mov rdi, rax 将返回值显式传递给下一个调用时，
            // containerValues 中的 RetValue 代表"前一个调用的返回值作为当前调用的参数"。
            // 配合 handle_call 后清除 caller-saved 寄存器，只有被显式赋值的寄存器
            // 会持有 RetValue，因此不再需要跳过。

            val existing = seenValues[valueStr]
            if (existing != null) {
                val existingIndex = paramRegList.indexOf(existing.first)
                val currentIndex = paramRegList.indexOf(reg)
                if (currentIndex < existingIndex) {
                    effectiveParams.removeIf { it.first == existing.first }
                    effectiveParams.add(reg to value)
                    seenValues[valueStr] = reg to value
                }
            } else {
                seenValues[valueStr] = reg to value
                effectiveParams.add(reg to value)
            }
        }

        if (effectiveParams.isEmpty()) return false

        // 应用参数 (不再要求严格连续性，因为某些中间寄存器可能被 call 返回值覆盖)
        for ((reg, value) in effectiveParams) {
            val parameter = Parameter(parseOperand(reg), this)
            call.paramMap[parameter] = value
        }
        return true
    }

    /**
     * 根据callee分析出的参数寄存器列表，从当前block的containerValues中提取参数值
     *
     * 优先使用 containerValues（数据流分析结果），
     * 回退到 Variable.calcImmediate（静态立即值）
     */
    private fun applyCalleeParams(call: CallInsn, paramRegs: List<String>) {
        val analyzer = this.method.analyzer
        for (reg in paramRegs) {
            val isFloat = analyzer.floatRegisters.contains(reg)
            val parameter = Parameter(this.parseOperand(reg), this)

            // 优先从 containerValues 获取当前寄存器的运行时值
            // RetValue 也是有效值：代表前一个调用的返回值被显式传递 (mov rdi, rax)
            val containerValue = getContainerValue(reg)
            if (containerValue != null) {
                call.paramMap[parameter] = containerValue
            } else {
                // 回退到静态立即值；连立即值都算不出来时用寄存器名做符号值 ——
                // callee 已经告诉我们这个位置有一个参数，值不知道不等于参数不存在。
                call.paramMap[parameter] =
                    createVariable(parseOperand(reg)).calcImmediate(isFloat) ?: reg
            }
        }
    }

    fun lookupMethodInfoAndApplyResult(call: CallInsn): Boolean {

        // 优先使用 SVM 元数据映射（从 NativeImage 堆中提取的方法名）
        val svmInfo = this.method.binaryFile.svmMapping().getMethodInfo(call.target)
        if (svmInfo != null) {
            call.targetMethodName = svmInfo.qualifiedName
            call.distance = 0.0
            call.lookupTime = 0
            call.static = false  // SVM 无法确定 static，默认 false

            if (method.binaryFile is io.vlinx.image.analyzer.binfile.Amd64BinaryFile) {
                val signature = io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi.at(method.binaryFile, call.target)
                if (signature != null) {
                    // Integer callees also contribute existing return captures and
                    // array value proofs. Preserve that analysis; supplement only
                    // a demonstrably incomplete argument list. SSE calls require
                    // explicit descriptors because the old path omits that bank.
                    val floating = signature.arguments.values.any { it == "float" || it == "double" }
                    if (!floating) {
                        analyzeCalleeAndApplyParams(call)
                        // A public descriptor proves absence of a result even when
                        // native leaf inference mistakes a scratch RAX for one.
                        if (signature.returnType == "void") call.retValue.type = "void"
                        val receiverOnly = !signature.isStatic && signature.arguments.values.singleOrNull() == svmInfo.className
                        if(receiverOnly) {
                            call.nativeReceiverOnly=true
                            call.retValue.type=signature.returnType
                            method.nativeScalarCalls.add(call.addr)
                        }
                        // boolean/char 实参在寄存器里只是整数，必须按签名给出类型，否则
                        // println(char) 会打印成数字、println(boolean) 打印成 0/1。
                        if (!receiverOnly && call.paramMap.size >= signature.arguments.size && signature.arguments.values.none { it == "boolean" || it == "char" }) return true
                        call.paramMap.clear()
                    }
                    for ((operand, type) in signature.arguments) {
                        val parameter = Parameter(parseOperand(operand), this)
                        parameter.type = type
                        val stack = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.stack(operand)
                        val name = if (stack == null) operand else "sp_${stack.offset}"
                        val value = getContainerValue(name)
                            ?: createVariable(parseOperand(operand)).calcImmediate(type == "float" || type == "double") ?: name
                        call.paramMap[parameter] = if (type == "boolean") when (value.toString()) {
                            "0" -> "false"; "1" -> "true"; "true", "false" -> value
                            else -> if (value is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation) io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation("nonZero", 4, listOf(value)) else "($value != 0)"
                        } else if (type == "char") io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.number(value.toString())?.let { code ->
                            if (code in 0x20L..0x7eL && code != '\''.code.toLong() && code != '\\'.code.toLong()) "'${code.toInt().toChar()}'" else "(char) $code"
                        } ?: io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation("charCast", 4, listOf(value))
                        else value
                    }
                    call.static = signature.isStatic
                    if (floating) call.retValue.type = signature.returnType
                    return true
                }
            }

            if (this.method.analyzer.skipMethodNames.contains(svmInfo.qualifiedName)) {
                call.removable = true
            }

            // SVM 只提供类名和方法名，无参数类型信息，通过 callee 分析推断参数
            analyzeCalleeAndApplyParams(call)
            return true
        }

        if (!this.method.analyzer.options.lookupMethodName) {
            // lookup 未启用且 SVM 无映射时，通过分析 callee 来推断参数
            return analyzeCalleeAndApplyParams(call)
        }

        try {
            applyMethodName(call)
        } catch (_: Throwable) {
            // Lookup service unavailable, fall back to callee analysis
            return analyzeCalleeAndApplyParams(call)
        }
        if (call.distance > Constants.METHOD_LOOKUP_DISTANCE_THRESHOLD) {
            call.targetMethodName = ""
            call.retValue.type = ""
            call.distance = 0.0
            return false
        }

        if (this.method.analyzer.skipMethodNames.contains(call.targetMethodName.split("(")[0].trim())) {
            call.removable = true
        }


        // 参数分析
//        call.paramMap.clear()
        val str = call.targetMethodName.split("(")[1].removeSuffix(")")
        var paramTypes = str.split(",").map { it.trim() }.toMutableList()

        if (!call.static) {
            val clazz = call.targetMethodName.substring(0, call.targetMethodName.lastIndexOf("."))
            paramTypes.add(0, clazz)
        }

        var paramIndex = 0
        var xmmIndex = 0
        var stackIndex = 0

        paramTypes.forEach { type ->
            if (Constants.BASIC_DATA_TYPES_FLOAT.contains(type)) {
                if (xmmIndex < this.method.analyzer.regFloatParamsSize) {
                    val reg = "xmm${xmmIndex++}"
                    applyRegParameter(call, reg, true)
                } else {
                    applyStackParameter(call, ++stackIndex, true)
                }
            } else {
                if (paramIndex < this.method.analyzer.regParamsSize) {
                    if (paramIndex == 0 && !call.static) {
                        // TODO 做一个已识别出的首参数与方法参数信息的对比，提高函数判断的准确性，或者给出错误提示
                    }
                    val reg = this.method.analyzer.paramRegisters[paramIndex++]
                    applyRegParameter(call, reg, false)
                } else {
                    applyStackParameter(call, ++stackIndex, false)
                }
            }
        }

        return true
    }

    private fun lookupAll(insn: CallInsn, targetMethod: Method) {
        val result = Client.lookupMethodName(targetMethod)
        applyResult(insn, result!!)
        Caches.methodNames[insn.target] = result
    }

    fun parseOperand(opStr: String): Operand {
        val analyzer = this.method.analyzer

        if (analyzer.specialRegisters.contains(opStr)) {
            return SpecialOperand(opStr, this)
        } else if (analyzer.dataRegisters.contains(opStr)) {
            return RegOperand(opStr, this)
        } else if (opStr.contains("ptr")) {
            return PointerOperand(opStr, this)
        } else if (opStr.startsWith("[") && opStr.endsWith("]")) {
            // ARM64 内存寻址: [xN+offset] (由 Aarch64CodeAnalyzer.normalizeOperand 转换后的格式)
            val inner = opStr.removePrefix("[").removeSuffix("]")
            if (inner.contains(analyzer.tlabRegister)) {
                return TLabOperand(inner, this)
            } else if (inner.contains(analyzer.stackRegister)) {
                return PointerOperand("qword ptr $opStr", this)
            } else {
                return PointerOperand("qword ptr $opStr", this)
            }
        } else if (NumberUtils.isValidNumber(opStr)) {
            return ImmOperand(opStr, this)
        } else if (opStr.contains("+") || opStr.contains("-") || opStr.contains("*")) {
            return ExprOperand(
                opStr.removePrefix("[").removeSuffix("]").trim(), this
            )
        } else {
            throw Exception("Unknown operand: $opStr")
        }
    }

    fun createVariable(operand: Operand): Variable {
        if (operand is RegOperand || operand is PointerOperand || operand is ImmOperand || operand is VarStrOperand) {
            return Variable(operand, this)
        }

        throw Exception("Can't create variable from operand $operand")

    }

    private fun checkParameter(operand: Operand) {

        if (operand is ImmOperand) {
            return
        }

        when (operand) {
            is RegOperand -> {
                // 浮点形参走 xmm0–7，调用约定里跟整数寄存器是并列的。原来只认整数寄存器，
                // 浮点形参永远发现不了，调用点上浮点实参整个丢掉(parameter 实测)。
                val name = operand.toString()
                if (this.method.analyzer.paramRegisters.contains(name) ||
                    this.method.analyzer.floatRegisters.contains(name)) {
                    val param = Parameter(operand, this)
                    this.method.addParameter(param)
                }
            }

            is PointerOperand -> {
                if (operand.addr is StackOperand) {
                    val exprStr = operand.addr.opStr.replace(this.method.analyzer.stackRegister, "0")
                    val expr = Expression(exprStr)
                    val result = expr.calc(this, false)
                    if (NumberUtils.isValidNumber(result)) {
                        val index = NumberUtils.toLong(result!!)
                        // 大于stackSize，说明是参数，多减一个8，是因为还有一个单元存储着函数返回值
                        if (index > this.method.stackSize) {
                            val pointerOp =
                                PointerOperand(
                                    "${operand.ptrType} ptr [${this.method.analyzer.stackRegister} + ${index - this.method.stackSize - 8}]",
                                    this
                                )
                            val param =
                                Parameter(pointerOp, this)
                            this.method.addParameter(param)
                        }
                    }
                }

            }
        }
    }

    fun applyMethodName(insn: CallInsn) {

        if (Caches.methodNames[insn.target] != null) {
            applyResult(insn, Caches.methodNames[insn.target]!!)
            return
        }

        // 优先尝试 SVM 元数据映射
        val svmInfo = this.method.binaryFile.svmMapping().getMethodInfo(insn.target)
        if (svmInfo != null) {
            insn.targetMethodName = svmInfo.qualifiedName
            insn.distance = 0.0
            insn.lookupTime = 0
            insn.static = false
            // 缓存结果以供后续使用
            val result = mapOf<String, Any?>(
                "target" to "${svmInfo.qualifiedName}():void",
                "distance" to 0.0,
                "time" to 0.0,
                "static" to false
            )
            Caches.methodNames[insn.target] = result
            return
        }

        if (insn.paramMap.isNotEmpty()) {
            val firstArg = insn.paramMap.values.first()
            if (firstArg is InstanceInfo) {
                insn.targetInstance = firstArg
            } else if (firstArg is Variable) {
                val value = getVariableImmValue(firstArg, false)
                if (value is InstanceInfo) {
                    insn.targetInstance = value
                }
            }
        }

        val targetMethod = this.method.binaryFile.getMethod(insn.target, false)
            ?: throw Exception("Could not read method at 0x${insn.target.toString(16)}")

        // TODO tlab变量，分配相应的targetInstance
        if (insn.targetInstance != null) {
            if (!lookupInstance(insn, targetMethod)) {
                if (!lookupStatic(insn, targetMethod)) {
                    lookupAll(insn, targetMethod)
                }
            }
        } else {
//            if (!lookupStatic(insn, targetMethod)) {
            lookupAll(insn, targetMethod)
//            }
        }
    }

    fun addInsn(insn: IR0Insn, removable: Boolean = false) {
        if (insn !is BasicInsn) {
            if (AppOptions.debug) {
                Logger.DEBUG("Add $insn")
            }
        }

        if (removable) {
            insn.removable = true
        }

        this.insns.add(insn)
    }

    fun addStmt(stmt: IR1Stmt) {
        this.stmts[stmt.insn.addr to stmt.insn.expansionIndex] = stmt
    }

    fun analyzed(insn: IR0Insn): Boolean {
        return this.stmts[insn.addr to insn.expansionIndex] != null
    }


    fun getStmt(addr: Long): IR1Stmt? {
        return this.stmts.values.firstOrNull { it.insn.addr == addr }
    }


    fun previousInsn(): IR0Insn? {

        if (this.insns.lastIndex == 0) {
            return null
        }

        // 由于都是先add再remove，实际previousInsn为prePreviousInsn
        return this.insns[this.insns.lastIndex - 1]
    }

    fun removeLastInsn() {
        this.insns.removeLastOrNull()
    }

    fun firstInsn(): IR0Insn? {
        return this.insns.firstOrNull()
    }

    fun lastInsn(): IR0Insn? {
        return this.insns.lastOrNull()
    }

    fun lastStmt(): IR1Stmt? {
        return this.stmts.values.lastOrNull()
    }


    fun getStmts(): Iterator<IR1Stmt> {
        return this.stmts.values.iterator()
    }

    fun getVariableImmValue(opStr: String, float: Boolean): Any? {
        val op = parseOperand(opStr)
        return getVariableImmValue(createVariable(op), float)
    }

    fun getVariableImmValue(variable: Any?, float: Boolean): Any? {
        if (variable !is Variable) {
            return variable
        }

        var value = this.varMap[variable]

        if (value is Variable) {
            if (value == variable) {
                return variable
            }
            return getVariableImmValue(value.calcImmediate(float), float)
        }

        // varMap中没有存储，而直接被使用了，就有可能是Parameter
        if (value == null) {
            // 检查是否符合Parameter规则，符合则加入Method的Parameter
            checkParameter(variable.location)
            return variable
        }

        return value
    }

    // 这个主要在analyze的extractRegisterAssigns阶段使用，平常使用getVariableImmValue
    fun getVariableValue(variable: Variable): Any? {
        val value = this.varMap[variable]

        val definedAddr = getVariableLastDefinedAddr(variable.toString())

        // value中可能也包含变量，找出value中变量最后定义的地址
        var valueDefinedAddr = getVariableLastDefinedAddrRecursively(value.toString())

        // TODO 验证下什么时候会适用这种情况
        if (valueDefinedAddr > definedAddr) {
            return variable
        }

        return value
    }


    fun setVariableValue(variable: Variable, value: Any?) {
        if (value == null) {
            this.varMap[variable] = variable
        } else {
            this.varMap[variable] = value
        }

    }

    private fun compareVarMaps(map1: HashMap<Variable, Any?>, map2: HashMap<Variable, Any?>): HashSet<Variable> {

        val diff = HashSet<Variable>()

        // 双向比较: 同时遍历 map1 和 map2 的 key, 确保不会因比较顺序遍漏差异变量
        val allKeys = LinkedHashSet<Variable>()
        allKeys.addAll(map1.keys)
        allKeys.addAll(map2.keys)

        allKeys.forEach { variable ->
            if (variable.location !is RegOperand) {
                return@forEach
            }

            val value1 = map1[variable]
            val value2 = map2[variable]

            if (value1 == null || value2 == null) {
                return@forEach
            }

            if (value1.toString() == value2.toString()) {
                return@forEach
            }

            if (NumberUtils.isValidNumber(value1.toString()) && NumberUtils.isValidNumber(value2)) {
                try {
                    if (NumberUtils.toLong(value1.toString()) == NumberUtils.toLong(value2.toString())) {
                        return@forEach
                    }
                } catch (e: Exception) {
                    // ignore
                }
            }

            diff.add(variable)
        }

        return diff
    }

    fun extractRegisterAssigns(input: BlockNode?) {
        this.varMap.clear()

        input?.let {
            this.varMap.putAll(it.value.varMap)
            this.varDefinedAddr.putAll(it.value.varDefinedAddr)
        }

        this.diffVariables.forEach { this.varMap[it] = it }

        for (insn in this.insns) {
            when (insn) {
                is AssignInsn -> {
                    extractRegValuesInAssign(insn)
                }

                is CallInsn -> {
                    extractRegValuesInCall(insn)
                }

                is IfInsn -> {
                    extractRegValuesInIf(insn)
                }
            }
        }
    }

    private fun extractRegValuesInAssign(insn: AssignInsn) {

//        if (insn.variable.location !is RegOperand) {
//            insn.variable = this.createVariable(
//                VarStrOperand(
//                    Expression(insn.variable.toString()).extractRegValue(this).toString(),
//                    this
//                )
//            )
//        }
//
//        if (insn.value !is StringInstanceInfo) {
//            insn.value = Expression(insn.value.toString()).extractRegValue(this)
//        }
//
//        // 自赋值变量不展开
//        val visitor = analyzeAssignAndValues(insn.value.toString())
//        if (visitor.values.contains(insn.variable.toString())) {
//            this.varMap[insn.variable] = insn.variable
//        } else {
//            this.varMap[insn.variable] = insn.value
//        }
//
//        this.varDefinedAddr[insn.variable.toString()] = insn.addr

    }

    private fun extractRegValuesInCall(insn: CallInsn) {
        // 仅在展开寄存器赋值的时候使用
        insn.paramMap.keys.forEach { param ->
            // TODO param 要有float标识
            if (!io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.paramMap[param]))
                insn.paramMap[param] = Expression(insn.paramMap[param].toString()).extractRegValue(this)
        }
    }

    private fun extractRegValuesInIf(insn: IfInsn) {
        if (!io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.leftStmt))
            insn.leftStmt = Expression(insn.leftStmt.toString()).extractRegValue(this)
        if (!io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.rightStmt))
            insn.rightStmt = Expression(insn.rightStmt.toString()).extractRegValue(this)

        if (insn.toString().contains("ignore")) {
            insn.removable = true
        }
    }

    private val ELIM_TRACE = System.getenv("NIA_ELIM_TRACE") == "1"

    fun eliminateRedundantAssigns(assignNeededVariables: HashSet<String>, route: Route): HashSet<String> {

        for (insn in this.insns.reversed()) {

            if (insn.removable) {
                continue
            }

            val visitor = analyzeAssignAndValues(insn)

            if (insn is AssignInsn) {

                route.removeMap[insn.addr] = false

                // 只有针对寄存器赋值才可以相对安全移除
                if (method.analyzer.dataRegisters.contains(insn.variable.toString())) {
                    if (this.inLoop) {
                        // 循环体内的寄存器赋值不移除，因为它们在下一次迭代中会被使用
                        route.removeMap[insn.addr] = false
                    } else {
                        route.removeMap[insn.addr] = !assignNeededVariables.contains(insn.variable.toString())
                    }
                }

            }

            if (ELIM_TRACE) io.vlinx.logging.Logger.INFO("elim-trace ${insn.javaClass.simpleName} ${insn} assign=${visitor.assign} values=${visitor.values} remove=${route.removeMap[insn.addr]} needed=$assignNeededVariables")
            assignNeededVariables.remove(visitor.assign)

            if (insn is AssignInsn) {
                // 不移除才需要添加到需求清单
                route.removeMap[insn.addr]?.let {
                    if (!it) assignNeededVariables.addAll(visitor.values)
                }
            } else {
                assignNeededVariables.addAll(visitor.values)
            }


        }

        return assignNeededVariables
    }

    fun analyzeAssignAndValues(insn: IR0Insn): AssignVisitor =
        io.vlinx.image.analyzer.ir0.analysis.IR0VariableReads.analyze(insn)

    fun analyzeAssignAndValues(stmt: String): AssignVisitor =
        io.vlinx.image.analyzer.ir0.analysis.IR0VariableReads.analyze(stmt)

    fun getVarMapClone(): HashMap<Variable, Any?> {
        return this.varMap.clone() as HashMap<Variable, Any?>
    }

    fun addInputVarMap(map: HashMap<Variable, Any?>) {
        this.inputVarMaps.add(map)
    }

    // 一个block可能从多个block进入，
    fun calcDiffVars() {
        this.diffVariables.clear()
        if (this.inputVarMaps.size <= 1) {
            return
        }

        val arr = this.inputVarMaps.toTypedArray()

        for (i in arr.indices) {
            val map1 = arr[i]

            for (j in i + 1 until arr.size) {
                val map2 = arr[j]
                val diff = compareVarMaps(map1, map2)
                this.diffVariables.addAll(diff)
            }

        }

    }

    private fun getVariableLastDefinedAddr(varStr: String): Long {
        varDefinedAddr[varStr]?.let { return it }
        return -1L
    }

    private fun getVariableLastDefinedAddrRecursively(varStr: String): Long {

        // 一个varStr中可能嵌了好几个var，如var@[var@[rdi+8] * 8+0xc]，所以需要用parser与visitor把所有variables都找出来
        val lexer =
            StatementLexer(CharStreams.fromString(varStr))
        lexer.removeErrorListeners()
        val stream = CommonTokenStream(lexer)
        val parser = StatementParser(stream)
        parser.removeErrorListeners()
        val tree = parser.stmt()
        val visitor = VariableVisitor()
        visitor.visit(tree)

        val list = ArrayList<Long>()
        for (variable in visitor.variables) {
            varDefinedAddr[variable]?.let {
                // tlab本质就是一个imm值，不是一个variable，将其定义时间设定为-1
                val regex = Regex("var@\\[tlab_[0-9]+\\]")
                if (variable.toString().matches(regex)) {
                    list.add(-1)
                } else {
                    list.add(it)
                }
            }
        }

        if (list.isNotEmpty()) {
            return Collections.max(list)
        }

        return -1L

    }

    fun reGenerateVarMap(input: BlockNode?) {
//        this.varMap.clear()
//        input?.let { this.varMap.putAll(input.value.varMap) }
//
//        for (insn in this.insns) {
//            if (insn !is AssignInsn) continue
//            val value = Expression(insn.value.toString()).extractRegImmValue(this)
//            this.varMap[insn.variable] = value
//        }

    }

    fun getContainerValue(containerStr: String): Any? {
        // 寄存器能展开，不能展开，返回什么值，都在这里判断
        val value = this.containerValues[containerStr]
        if (value == null && this.method.analyzer.paramRegisters.contains(containerStr)) {

        }

        return value
    }

    /** 本块内某个容器最后一次被写入的位置；本块没写过时返回 null */
    fun getLocalDefIp(name: String): Long? = this.localDefIps[name]

    fun setContainerValue(container: Container, value: Any?) {
        val key = container.toString()
        // 别的容器要是拿这个寄存器的裸名字当值(`rsi = rdi` 之后 rsi 的值是字符串 "rdi"),
        // 现在 rdi 改了, 那个名字就不再代表当初的值。让它们退回自己的名字 ——
        // stringarray 实测: `rsi = rdi; rdi = PrintStream; writeln(rdi, rsi)` 的第二个实参
        // 原来写成 rdi, 被认成 PrintStream。
        if (method.analyzer.dataRegisters.contains(key)) {
            for ((other, v) in containerValues) {
                if (other != key && v is String && v == key) containerValues[other] = other
            }
        }
        this.containerValues[key] = value
        this.localDefIps[key] = this.ip
        // 循环体重新分析过程中，记录被写入的栈变量
        if (loopReprocessing && key.startsWith("sp_")) {
            reprocessingDirtyStackVars.add(key)
        }
        // 循环体重新分析过程中，记录被赋值的寄存器
        // 后续同block内引用该寄存器时直接使用寄存器名，不再展开表达式
        if (loopReprocessing && method.analyzer.dataRegisters.contains(key)) {
            reprocessingAssignedRegisters.add(key)
        }
    }

    /**
     * 通过名称直接设置containerValue，用于跨block的数据流传播。
     * 当前驱block计算了某个寄存器的值，后继block需要继承该值时使用。
     */
    fun setContainerValueByName(name: String, value: Any?) {
        this.containerValues[name] = value
        this.localDefIps[name] = this.ip
    }

    fun setContainerValues(block: Block) {
        this.containerValues.putAll(block.containerValues)
    }

    /**
     * 清除指定寄存器的containerValues，用于循环体重新分析
     * 循环体中的寄存器值来自上一次迭代（或初始值），不应使用循环前的常量值
     */
    fun clearRegisterContainerValues(regs: Set<String>) {
        regs.forEach { this.containerValues.remove(it) }
    }

}
