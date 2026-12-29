package io.vlinx.image.analyzer.ir1.analysis

import com.google.common.collect.HashBasedTable
import com.googlecode.aviator.AviatorEvaluator
import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.binfile.block.IfBlockNode
import io.vlinx.image.analyzer.binfile.block.WhileBlockNode
import io.vlinx.image.analyzer.ir0.analysis.data.instance.ClassInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceFieldInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.UnresolvedInstanceInfo
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.parser.statement.StatementParser
import io.vlinx.image.analyzer.ir0.variable.RetValue
import io.vlinx.image.analyzer.ir0.variable.Variable
import io.vlinx.image.analyzer.meta.PrimitiveTypes
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.binfile.scope.Scope
import io.vlinx.image.analyzer.ir0.insn.*
import io.vlinx.image.analyzer.ir1.stmt.*
import io.vlinx.image.analyzer.ir1.variable.*
import io.vlinx.image.analyzer.ir1.visitor.ExpressionVisitor
import io.vlinx.image.analyzer.meta.Operators
import io.vlinx.image.analyzer.util.ClassNameUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.logging.Logger
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream
import kotlin.system.exitProcess


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-02
 * @version 1.0.0
 */


/*
    ir0->ir1
    1. 类的初始化整合
    2. 数组的初始化整合
    3. 变量的重命名
    4. 指针的去除
    5. 重复赋值再优化
 */

class IR1Analyzer(val method: Method) {

    private val instances = HashBasedTable.create<String, String, IInstance>()
    private val items = HashBasedTable.create<IVariable, String, IVariableItem>()

    private val variables = HashMap<String, IVariable>()
    private val scopes = LinkedHashMap<Long, Scope>()
    // Prevents O(N!) re-analysis: depthFirstPreOrder inside analyzeIfBlockNode traverses
    // the full CFG graph, so subsequent IfBlockNodes and all their descendants get visited
    // repeatedly. Each block should only be analyzed once (in the first scope encountered).
    private val visitedBlocks = HashSet<BlockNode>()

    fun analyze(): Scope {

        val dfs = method.depthFirstPreOrder(method.root)
        val scope = Scope()
        for (child in dfs) {
            analyzeBlockNode(child, scope)
        }

        // catch 代码体不在 root 出发的图里，得单独抬升，否则块里只有机器指令
        for (node in method.isolatedCatchBodyNodes) {
            for (child in method.depthFirstPreOrder(node)) analyzeBlockNode(child, scope)
        }

        return scope
//        renameInstances()
    }

    private fun analyzeBlockNode(blockNode: BlockNode, scope: Scope) {
        // Guard: each block is analyzed exactly once; the recursive DFS inside
        // analyzeIfBlockNode / analyzeWhileBlockNode can revisit blocks that the
        // outer DFS already queued — skip them to avoid O(N!) blowup.
        if (!visitedBlocks.add(blockNode)) return

        try {
            when (blockNode) {
                is IfBlockNode -> {
                    analyzeIfBlockNode(blockNode, scope)
                }

                is WhileBlockNode -> {
                    analyzeWhileBlockNode(blockNode, scope)
                }

                else -> {
                    analyzeSimpleBlockNode(blockNode, scope)
                }
            }
        } catch (t: Throwable) {
            // ARM64 复杂表达式可能导致分析失败，跳过此 block 继续
            Logger.ERROR("  IR1 block analysis error (skipped): ${t.message}")
        }


    }

    private fun analyzeIfBlockNode(ifNode: IfBlockNode, scope: Scope) {
        scope.addBlockNode(ifNode)
        analyzeSimpleBlockNode(ifNode.header, null)
        ifNode.getThenNode()?.let {
            val thenScope = Scope()
            scope.addChild(thenScope)
            val dfs = method.depthFirstPreOrder(it)
            for (child in dfs) {
                analyzeBlockNode(child, thenScope)
            }
        }
        if (ifNode.type == IfBlockNode.Type.IF_THEN_ELSE || ifNode.type == IfBlockNode.Type.IF_GOTO_ELSE) {
            ifNode.getElseNode()?.let {
                val elseScope = Scope()
                scope.addChild(elseScope)
                val dfs = method.depthFirstPreOrder(it)
                for (child in dfs) {
                    analyzeBlockNode(child, elseScope)
                }
            }
        }

    }

    private fun analyzeWhileBlockNode(whileNode: WhileBlockNode, scope: Scope) {
        scope.addBlockNode(whileNode)
        if (whileNode.type == WhileBlockNode.Type.WHILE) {
            analyzeSimpleBlockNode(whileNode.header, null)
        }

        val dfs = method.depthFirstPreOrder(whileNode.getLoopNode())
        val loopScope = Scope()
        scope.addChild(loopScope)
        for (child in dfs) {
            analyzeBlockNode(child, loopScope)
        }

    }


    private fun analyzeSimpleBlockNode(blockNode: BlockNode, scope: Scope?) {
        val block = blockNode.value

        for (insn in block.insns) {
            val keepRemovableAssign = insn is AssignInsn &&
                (insn.variable is UnresolvedInstanceInfo || insn.value is UnresolvedInstanceInfo)

            // 如果已经分析过这个insn,直接跳过,不要覆盖已有的stmt
            if (block.analyzed(insn)) {
                continue
            }

            if (insn.removable && !keepRemovableAssign) {
                // 对于 IfInsn，即使标记为 removable 也要创建 IfStmt，
                // 因为 else 分支可能包含用户代码（如 main 内联到 runCore0 时，
                // then 分支是 SVM 内部代码被标记为 removable，但 else 分支是用户代码）。
                // 代码生成器的 SVM condition folding 逻辑会正确处理这种情况。
                if (insn is IfInsn) {
                    try {
                        val stmt = analyzeInsn(insn)
                        stmt.removable = true
                        block.addStmt(stmt)
                    } catch (_: Throwable) { }
                }
                continue
            }
            try {
                val stmt = analyzeInsn(insn)
                block.addStmt(stmt)
            } catch (t: Throwable) {
                // ARM64 产生的复杂表达式可能无法被 ANTLR 解析，创建 UnresolvedStmt 并继续
                block.addStmt(UnresolvedStmt(insn.brief(), insn))
            }
        }



        scope?.addBlockNode(blockNode)
    }

    private fun analyzeInsn(insn: IR0Insn): IR1Stmt {
        val stmt = when (insn) {
            is AssignInsn -> analyzeAssign(insn)
            is WhileInsn -> WhileStmt(
                analyzeIf(insn).condition,
                insn
            )

            is IfInsn -> analyzeIf(insn)
            is ContinueInsn -> ContinueStmt(insn)
            is BreakInsn -> BreakStmt(insn)
            is CallInsn -> analyzeCall(insn)
            is RetInsn -> ReturnStmt(insn)
            is BasicInsn -> UnresolvedStmt(insn.brief(), insn)
            else -> throw Exception("Invalid IR0Insn $insn")
        }

        return stmt
    }

    private fun hasTopLevelBitwise(text: String): Boolean {
        var depth = 0
        var quote: Char? = null
        var i = 0
        while (i < text.length) {
            val c = text[i]
            if (quote != null) {
                if (c == '\\') i++ else if (c == quote) quote = null
            } else when (c) {
                '"', '\'' -> quote = c
                '(', '[' -> depth++
                ')', ']' -> depth--
                '&', '|' -> if (depth == 0) {
                    if (i + 1 < text.length && text[i + 1] == c) i++
                    else if (i > 0 && text[i - 1] == c) Unit
                    else if (i + 1 < text.length && text[i + 1] == '=') Unit
                    else return true
                }
                '^' -> if (depth == 0 && !(i + 1 < text.length && text[i + 1] == '=')) return true
            }
            i++
        }
        return false
    }

    private fun analyzeIf(insn: IfInsn): IfStmt {
        val rawCondition = "${insn.leftStmt} ${insn.symbol} ${insn.rightStmt}"
        val parsed = if (io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.leftStmt) ||
            io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.rightStmt))
            Expression(arrayListOf(nativeExpression(insn.leftStmt), insn.symbol, nativeExpression(insn.rightStmt)))
        else if (insn is WhileInsn) runCatching { extractExpression(rawCondition) }.getOrNull()
            else extractExpression(rawCondition) as Expression
        var condition = if (parsed is Expression) analyzeCondition(parsed) else
            Expression(arrayListOf(insn.leftStmt.toString(), insn.symbol, insn.rightStmt.toString()))

        // 条件是先拼成字符串再交给 ANTLR 解析的，而 unresolved@[[...]] 这种形式解析器
        // 认不出来（错误监听器又是关掉的），结果是比较运算符连同右边的操作数一起丢掉，
        // if (x.length == 0) 变成 if (x)。条件必须是布尔表达式，这是 Java 的硬性事实，
        // 输出里出现 if(某个值) 一定是丢了东西。
        // 判据：原串里有比较运算符，解析结果里没有 → 解析有损，改用原始的三段式。
        // 解析器的语法里没有三元运算符，? 和 : 会被静默丢掉，同样算解析有损。
        val lostTernary = rawCondition.contains(" ? ") && !condition.toString().contains("?")
        if (insn.symbol.isNotEmpty() && !condition.toString().contains(insn.symbol) || lostTernary) {
            condition = Expression(
                arrayListOf(
                    insn.leftStmt.toString(),
                    insn.symbol,
                    insn.rightStmt.toString()
                )
            )
        }

        if (condition.items.size == 3 && condition.items[1].toString() in setOf("==", "!=")) {
            for ((referenceIndex, zeroIndex) in listOf(0 to 2, 2 to 0)) {
                val value = condition.items[referenceIndex]
                val rawOperand = if (referenceIndex == 0) insn.leftStmt else insn.rightStmt
                fun arrayDescriptor(v: Any?): String? = when(v) {
                    is io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo -> v.className.takeIf { it.startsWith("[") }
                    is io.vlinx.image.analyzer.ir0.variable.RetValue -> v.arrayDescriptor
                    is io.vlinx.image.analyzer.ir0.analysis.data.Expression -> v.items.singleOrNull()?.let(::arrayDescriptor)
                    else -> null
                }
                val rawArray = arrayDescriptor(rawOperand)
                val localType = (method.analyzer as? io.vlinx.image.analyzer.ir0.analysis.Amd64CodeAnalyzer)?.nativeArrayLocalType(rawOperand.toString())
                val type = localType ?: rawArray?.let(ClassNameUtils::descriptorToType) ?: getTypeFromValue(value)
                if (type.endsWith("[]") && NumberUtils.equalsInt(condition.items[zeroIndex], 0)) {
                    condition.items[zeroIndex] = "null"
                }
            }
        }

        // Java 里 &、^、| 的优先级低于比较运算：a&3!=0 是 a&(3!=0)。
        // 比较两侧的操作数顶层带这三个运算符时必须加括号。
        if (condition.items.size == 3 && condition.items[1].toString().trim() in setOf("==", "!=", "<", ">", "<=", ">=")) {
            for (index in listOf(0, 2)) {
                val text = condition.items[index].toString().trim()
                // test x,x 生成的 x&x 就是 x 本身
                val same = Regex("^([A-Za-z_][A-Za-z0-9_.]*)\\s*&\\s*\\1$").find(text)
                if (same != null) condition.items[index] = same.groupValues[1]
                else if (hasTopLevelBitwise(text)) condition.items[index] = "($text)"
            }
        }

        val ifStmt = IfStmt(condition, insn)

        if (condition.items.size == 3) {

            val item = condition.items[0]

            if (item is Field) {
                if ((item.ivar.type == "java.lang.String")
                    && NumberUtils.equalsInt(item.index, 12)
                ) {
                    if (condition.items[1] == Operators.NOT_EQUAL
                        && NumberUtils.isValidNumber(condition.items[2])
                        && NumberUtils.toInt(
                            condition.items[2]
                        ) == 0
                    ) {
                        ifStmt.removable = true
                    }
                } else if (condition.toString().endsWith(".f_4.f_4.f_0==0")) {
                    val instance = extractExpression(condition.toString().removeSuffix(".f_4.f_4.f_0==0"))
                    val type = getTypeFromValue(instance)
                    if (type == "java.lang.String") {
                        ifStmt.removeThen = true
                    }
                } else if (condition.toString().endsWith(".f_4.f_0==0")) {
                    val instance = extractExpression(condition.toString().removeSuffix(".f_4.f_0==0"))
                    val type = getTypeFromValue(instance)
                    if (type == "java.lang.String") {
                        ifStmt.removeThen = true
                    }
                }
            }


        }

        return ifStmt
    }

    private fun analyzeAssign(insn: AssignInsn): IR1Stmt {
        // 当 variable 是 UnresolvedInstanceInfo 时 (内存存储指令，如数组元素赋值),
        // 直接创建 UnresolvedStmt 保留原始语义 (unresolved@[[...]] = value)
        // ANTLR 无法解析 unresolved@[[...]] 格式的变量名
        if (insn.variable is UnresolvedInstanceInfo) {
            return UnresolvedStmt(insn.brief(), insn)
        }

        // 当 value 是 InstanceFieldInfo 时，直接从结构化数据构建 Field 作为值，
        // 避免序列化为字符串 (如 "Class{[I}_1.f[rdi]") 后 ANTLR 无法解析
        val expr: Any = if (io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(insn.value)) {
            nativeExpression(insn.value)
        } else if (insn.value is InstanceFieldInfo) {
            try {
                buildFieldFromInstanceFieldInfo(insn.value as InstanceFieldInfo)
            } catch (t: Throwable) {
                extractExpression(sanitizeValueString(insn.value.toString()))
            }
        } else {
            extractExpression(sanitizeValueString(insn.value.toString()))
        }
        val type = getTypeFromValue(expr)

        // 当 variable 是 InstanceFieldInfo 时，直接从结构化数据构建 Field，
        // 避免序列化为字符串 (如 "Class{[B}_1.f[4]") 后 ANTLR 无法解析
        val ivar: IVariable = if (insn.variable is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal) {
            val local = insn.variable as io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal
            if (local.type.endsWith("[]")) getInstance(local.name, local.type, true)!! else UnresolvedVariable(local.type, local.name)
        } else if (insn.variable is InstanceFieldInfo) {
            try {
                buildFieldFromInstanceFieldInfo(insn.variable as InstanceFieldInfo)
            } catch (t: Throwable) {
                // 父实例解析失败，回退到字符串解析
                processVariable(insn.variable.toString(), type)
            }
        } else {
            val variable = processVariable(insn.variable.toString(), type)
            if (insn.variable is io.vlinx.image.analyzer.ir0.analysis.data.Register &&
                (expr as? Expression)?.nativeType != null) {
                // A proved scalar write starts a new value lifetime. The register's
                // previous reference/runtime role cannot make this write removable.
                UnresolvedVariable(type, variable.toString()).also { it.removable = insn.removable }
            } else variable
        }

        var newCreate = insn.variable is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal
        if (ivar is IInstance) {
            newCreate = ivar.newCreate
            ivar.newCreate = false
        }
        val stmt = AssignStmt(ivar, expr, newCreate, insn)
        // 往数组的 length 字段写值是运行时分配数组时做的事，Java 源码里写不出这种语句，
        // 保留它只会在结果中多出一行 arr.length = n 的噪音。
        if (ivar is ArrayItem && ivar.length) {
            stmt.removable = true
        }
        return stmt
    }

    /**
     * 从 InstanceFieldInfo 直接构建 IR1 IVariableItem，绕过 ANTLR 字符串解析。
     * 当父类型是数组类型（描述符以 "[" 开头）时，创建 ArrayItem；
     * 否则创建 Field。这确保符号索引（如 "rdi"）在数组场景中不会被标记为 removable。
     */
    private fun buildFieldFromInstanceFieldInfo(fieldInfo: InstanceFieldInfo): IVariableItem {
        val parentType = when (val inst = fieldInfo.instance) {
            is ClassInstanceInfo -> inst.name
            is StringInstanceInfo -> "java.lang.String"
            else -> inst.className
        }
        val parentName = if (fieldInfo.instance is InstanceFieldInfo) {
            buildFieldFromInstanceFieldInfo(fieldInfo.instance as InstanceFieldInfo).toString()
        } else fieldInfo.instance.toString()
        val isArrayType = parentType.startsWith("[")

        val resolvedParentType = if (isArrayType) {
            ClassNameUtils.descriptorToType(parentType)
        } else {
            parentType
        }
        val parentInstance = getInstance(parentName, resolvedParentType, true)!!

        val offset: Any = if (fieldInfo.fieldOffset is Long) fieldInfo.fieldOffset
            else if (NumberUtils.isValidNumber(fieldInfo.fieldOffset)) NumberUtils.toLong(fieldInfo.fieldOffset)
            else fieldInfo.fieldOffset
        val offsetExpr = Expression(arrayListOf<Any>(offset))
        val type = getTypeFromValue(fieldInfo)

        return if (isArrayType && parentInstance is ArrayInstance) {
            ArrayItem(parentInstance, offsetExpr, type)
        } else {
            Field(parentInstance, offsetExpr, type)
        }
    }


    /** 镜像堆数组元素的写法，形如 `[I@0x267d10.f[32]`。 */
    private val heapArrayElement = Regex("""^\[+[\w./$;]*@0x[0-9a-fA-F]+\.f\[\d+]$""")

    private fun analyzeCall(insn: CallInsn): CallStmt {
        val arguments = ArrayList<Any?>()

        for (value in insn.paramMap.values) {
            if (value == null) {
                arguments.add(null)
            } else if (io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation.contains(value)) {
                arguments.add(nativeExpression(value))
            } else if (value is InstanceFieldInfo) {
                // InstanceFieldInfo 参数直接构建 Field，避免 ANTLR 解析失败
                try {
                    arguments.add(buildFieldFromInstanceFieldInfo(value))
                } catch (t: Throwable) {
                    arguments.add(extractExpression(value.toString()))
                }
            } else {
                // 镜像堆数组元素的写法(`[I@0x267d10.f[32]`)是 IR0 反查堆地址之后才有的形态，
                // 表达式文法里没有它。送进解析器不会报错 —— 解析走到 `.f[` 就停了，
                // 只剩前面的数组本身，偏移被静静吃掉，读的人再也看不出读的是第几个元素。
                // 这一种保持原样，其余照旧走解析(解析本身在做规范化，不能一并绕开),
                // 解析抛出的异常也照旧往上抛 —— 上层对解析失败的语句另有处理。
                val text = value.toString()
                if (heapArrayElement.matches(text)) {
                    arguments.add(text)
                } else {
                    arguments.add(extractExpression(text))
                }
            }
        }
        // Native argument types belong to the IR expression, not the input
        // assembly grammar (which cannot parse Java casts or literal suffixes).
        if (insn.explicitNativeArguments) {
            insn.paramMap.keys.forEachIndexed { index, parameter ->
                val value = arguments[index] ?: return@forEachIndexed
                arguments[index] = NativeCallSlots.typedExpression(value, parameter.type)
            }
        }
        return CallStmt(insn.getMethodName(), arguments.toMutableList(), insn.retValue, insn)
    }


    /**
     * 预处理 IR0 值字符串，将 ANTLR 无法解析的 mem@[addr] 替换为可解析的标识符。
     * 尝试从二进制文件读取实际常量值（如 double 100.0），
     * 如果读取失败则替换为安全标识符 mem_addr。
     */
    private fun sanitizeValueString(valueStr: String): String {
        if (!valueStr.contains("mem@[")) return valueStr
        return Regex("mem@\\[(\\d+)]").replace(valueStr) { match ->
            val addr = match.groupValues[1].toLongOrNull()
            if (addr != null) {
                try {
                    val memAddr = addr - method.binaryFile.getBinaryAddrPrefix()
                    val bytes = method.binaryFile.readMemory(memAddr, 8)
                    val doubleValue = io.vlinx.image.analyzer.util.LEByteUtils.toDouble(bytes)
                    if (doubleValue.isFinite() && doubleValue != 0.0) {
                        doubleValue.toString()
                    } else {
                        "mem_$addr"
                    }
                } catch (_: Exception) {
                    "mem_$addr"
                }
            } else {
                "mem_${match.groupValues[1]}"
            }
        }
    }

    private fun extractExpression(exprStr: String): Any {
        val expr = processExpression(exprStr)
        return extractExpression(expr)
    }

    private fun nativeExpression(value: Any?): Any = when (value) {
        is io.vlinx.image.analyzer.ir0.analysis.data.NativeInstanceField -> UnresolvedVariable(value.type, value.toString())
        is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarLocal -> if (value.type.endsWith("[]")) getInstance(value.name, value.type, true)!! else UnresolvedVariable(value.type, value.name)
        is io.vlinx.image.analyzer.ir0.analysis.data.NativeArrayCreation ->
            Expression(ArrayList(value.parts(nativeExpression(value.length))), value.type)
        is io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation ->
            Expression(ArrayList(value.parts(value.arguments.map(::nativeExpression))), value.type)
        is io.vlinx.image.analyzer.ir0.analysis.data.Expression -> {
            val items = ArrayList<Any>()
            items.add("(")
            value.items.forEach { item ->
                items.add(if (item is String && item in setOf("+", "-", "*", "/", "<<", ">>", ">>>", "&", "|", "^", "(", ")")) item else nativeExpression(item))
            }
            items.add(")")
            Expression(items)
        }
        else -> {
            val parsed = extractExpression(sanitizeValueString(value.toString()))
            if (parsed is Long && parsed !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) "${parsed}L" else parsed
        }
    }

    private fun extractExpression(expr: Expression): Any {
        for ((index, item) in expr.items.withIndex()) {
            // 在expr中是倾向于可以取到值的，如果取不到值，说明这个是参数
            if (item is UnresolvedVariable) {
                val location = Variable.getLocation(item.toString())
                val value = checkAndReadArrayValue(location)
                if (value != null) {
                    expr.items[index] = value
                } else {
                    val type = getTypeFromParameter(item.toString())
                    val ivar = processVariable(item.toString(), type)
                    if (ivar is IInstance && this.method.getParameter(item.toString()) != null) ivar.parameter = true
                    expr.items[index] = ivar
                }
            } else if (item is Expression) {
                expr.items[index] = extractExpression(item)
            }
        }

        if (expr.items.size == 1) {
            return expr.items.first()
        }

        return expr
    }

    private fun checkAndReadArrayValue(location: String): Any? {
        val expr = processExpression(location)
        var type: PrimitiveTypes? = null
        var arrayOffset = -1L
        for ((index, item) in expr.items.withIndex()) {
            if (item is InstanceInfo && item.className.startsWith("[")) {
                arrayOffset = item.offset
                expr.items[index] = item.offset

                var typeStr = ClassNameUtils.descriptorToType(item.className)
                if (typeStr.indexOf("[]") > -1) {
                    typeStr = typeStr.substring(0, typeStr.lastIndexOf("[]"))
                }
                type = ClassNameUtils.getPrimitiveType(typeStr)
                break
            }

        }

        if (arrayOffset == -1L) {
            return null
        }



        try {
            val offset = AviatorEvaluator.compile(expr.toString()).execute() as Long

            when (type) {
                PrimitiveTypes.BYTE -> return method.binaryFile.readByteFromHeap(offset)
                PrimitiveTypes.BOOLEAN -> TODO()
                PrimitiveTypes.CHAR -> TODO()
                PrimitiveTypes.SHORT -> return method.binaryFile.readShortFromHeap(offset)
                PrimitiveTypes.INT -> return method.binaryFile.readIntFromHeap(offset)
                PrimitiveTypes.LONG -> return method.binaryFile.readLongFromHeap(offset)
                PrimitiveTypes.FLOAT -> return method.binaryFile.readFloatFromHeap(offset)
                PrimitiveTypes.DOUBLE -> return method.binaryFile.readDoubleFromHeap(offset)
                PrimitiveTypes.REFERENCE -> return method.binaryFile.getInstanceFromHeap(offset)
                else -> {
                    TODO()
                }
            }

            return method.binaryFile.readIntFromHeap(offset as Long)
        } catch (e: Exception) {
            // ignore
        }

        return null

    }

    // 真正的是以字符串处理的方式处理variable
    private fun processVariable(varStr: String, type: String): IVariable {
        // location指变量所在的位置，如在ir0中变量为var@[rdi]，则此处location为rdi
        val location = Variable.getLocation(varStr)
        return parseLocation(location, type);
    }


    private fun processExpression(exprStr: String): Expression {
        // The statement grammar has no field postfix production. Protect typed array
        // paths as atoms before parsing arithmetic, then restore their structured values.
        val atoms = linkedMapOf<String, Any>()
        val quoted = BooleanArray(exprStr.length)
        var quote: Char? = null
        var escaped = false
        for (i in exprStr.indices) {
            val c = exprStr[i]
            if (quote != null) {
                quoted[i] = true
                if (escaped) escaped = false
                else if (c == '\\') escaped = true
                else if (c == quote) quote = null
            } else if (c == '"' || c == '\'') {
                quote = c
                quoted[i] = true
            }
        }
        val fieldPath = Regex("""(ret_\d+|Class\{\[+[^}]+}_\d+)((?:\.f\[[^\[\]]+])+)""")
        val protected = fieldPath.replace(exprStr) { match ->
            if (quoted[match.range.first]) return@replace match.value
            val base = match.groupValues[1]
            val descriptor = if (base.startsWith("ret_")) {
                method.getRetValue(base.removePrefix("ret_").toInt())?.arrayDescriptor
            } else base.substringAfter("Class{").substringBefore('}')
            if (descriptor == null || !descriptor.startsWith("[")) return@replace match.value
            var arrayType = ClassNameUtils.descriptorToType(descriptor)
            var name = base
            var item: ArrayItem? = null
            for (offset in Regex("""\.f\[([^\[\]]+)]""").findAll(match.groupValues[2])) {
                if (!arrayType.endsWith("[]")) return@replace match.value
                val raw = offset.groupValues[1]
                val index = if (NumberUtils.isValidNumber(raw)) Expression(arrayListOf(NumberUtils.toLong(raw)))
                    else processExpression(raw)
                item = ArrayItem(ArrayInstance(arrayType, name), index, "")
                // Negative offsets outside the length field describe runtime
                // metadata, not Java array elements. Leave them on the existing
                // internal-field path instead of publishing an invalid subscript.
                if (item.removable) return@replace match.value
                arrayType = item.type
                name = item.toString()
            }
            var key = "niaArrayAtom${atoms.size}"
            while (exprStr.contains(key)) key += "x"
            atoms[key] = item ?: return@replace match.value
            key
        }
        val lexer =
            StatementLexer(CharStreams.fromString(protected))
        lexer.removeErrorListeners()
        val stream = CommonTokenStream(lexer)
        val parser = StatementParser(stream)
        parser.removeErrorListeners()
        val tree = parser.expr()
        val visitor = ExpressionVisitor<Any>(this)
        val expression = visitor.process(tree)
        fun restore(expr: Expression) {
            for (i in expr.items.indices) {
                val item = expr.items[i]
                if (item is Expression) restore(item)
                else atoms[item.toString()]?.let { expr.items[i] = it }
            }
        }
        restore(expression)
        return expression
    }

    private fun parseLocation(location: String, type: String): IVariable {
        val expr = processExpression(location)
        if (expr.items.size == 1 && expr.items.first() is IVariable) {
            val ivar = expr.items[0] as IVariable

            // location中出现了UnresolvedVariable说明是Parameter
            if (ivar is UnresolvedVariable) {
                val _type = if (type.isNotBlank()) {
                    type
                } else {
                    getTypeFromParameter(ivar.name)
                }
                val theVar = getInstance(ivar.name, _type, true)!!
                if (theVar is IInstance && this.method.getParameter(ivar.name) != null) theVar.parameter = true
                return theVar
            } else if (ivar.type != type) {
                return getInstance(ivar.name, type, true)!!
            }

            return expr.items.first() as IVariable
        }

        return getItemFromExpression(expr, type)
    }

    private fun getItemFromExpression(_expression: Expression, type: String): IVariableItem {

        val expression = _expression.extracted()
        var mainInstance: IVariable? = null

        for ((index, item) in expression.items.withIndex()) {

            var value = item

            if (item is UnresolvedVariable) {
                value = processVariable(item.toString(), type)
            }

            if (value is IVariable) {
                mainInstance = value

                expression.items[index] = Operators.REMOVED
                var i = index - 1
                while (i >= 0) {
                    val op = expression.items[i]
                    if (op != Operators.LBRA) {
                        expression.items[i] = Operators.REMOVED
                        break
                    }
                    i--
                }

                var j = index + 1
                while (j < expression.items.size) {
                    val op = expression.items[j]
                    if (op != Operators.RBRA) {
                        expression.items[j] = Operators.REMOVED
                        break
                    }
                    j++
                }

                while (expression.items.remove(Operators.REMOVED)) {
                }

                break
            }
        }

        val index = expression.toString()

        if (mainInstance == null) {
            // 表达式中没有可解析的 IVariable（常见于 ARM64 未解析的堆地址表达式）
            // 创建一个 UnresolvedVariable 作为占位，后续 Field 构造会以它为 ivar
            mainInstance = UnresolvedVariable(type, index)
        }

        this.items.get(mainInstance, index)?.let { return it }

        val item = if (mainInstance is ArrayInstance) {
            ArrayItem(mainInstance, expression, "")
        } else {
            Field(mainInstance!!, expression, type)
        }

        if (item == null) {
            throw Exception("Convert expression to IInstanceItem error: $expression")
        }

        this.items.put(item.ivar, index, item)
        this.variables[item.name] = item
        return item
    }

    private fun getInstance(varName: String, type: String, create: Boolean): IInstance? {

        if (create) {
            val ivar = if (type.endsWith("[]")) {
                ArrayInstance(type, varName)
            } else {
                Instance(type, varName)
            }
            ivar.newCreate = true
            this.instances.put(varName, type, ivar)
            this.variables[varName] = ivar
            return ivar
        } else {
            return this.instances.get(varName, type)
        }

    }

    private fun getTypeFromValue(value: Any): String {

        when (value) {
            is ClassInstanceInfo -> {
                return ClassNameUtils.descriptorToType(value.name)
            }

            is StringInstanceInfo -> {
                return "java.lang.String"
            }

            is InstanceInfo -> {
                return value.className
            }

            is IVariable -> {
                if (value.type.isNotBlank()) {
                    return value.type
                }
            }

            is RetValue -> {
                if (value.type.isNotBlank()) {
                    return value.type
                }
            }

            is Expression -> {
                value.nativeType?.let { return it }
                // 检查表达式中是否包含算术/位运算符
                val hasArithmeticOp = value.items.any { it is Operators && it in listOf(
                    Operators.ADD, Operators.SUB, Operators.MUL, Operators.DIV,
                    Operators.AND, Operators.OR, Operators.XOR, Operators.SHL, Operators.SHR
                ) }

                for (item in value.items) {
                    val type = getTypeFromValue(item)
                    if (type.isNotBlank()) {
                        // 如果表达式包含算术运算符，跳过非数值类型
                        // 例如 x0+x5 中 x0 可能被错误地推断为 String[]（因为它是 main 方法的参数寄存器）
                        if (hasArithmeticOp && !isNumericType(type)) {
                            continue
                        }
                        return type
                    }
                }

                // 如果包含算术运算符但没有找到数值类型，默认为 int
                if (hasArithmeticOp) {
                    return "int"
                }
            }

        }

        if (NumberUtils.isValidNumber(value.toString())) {
            return if (value.toString().contains(".")) {
                val num = NumberUtils.toDouble(value)
                if (num < Float.MAX_VALUE && num > Float.MIN_VALUE) {
                    "float"
                } else {
                    "double"
                }
            } else {
                val num = NumberUtils.toLong(value)
                if (num < Int.MAX_VALUE && num > Int.MIN_VALUE) {
                    "int"
                } else {
                    "long"
                }
            }
        }

        if (value.toString() == "true" || value.toString() == "false") {
            return "boolean"
        }

        // XMM 寄存器 (xmm0-xmm15) 始终用于浮点运算，类型为 double
        if (value.toString().matches(Regex("xmm\\d+"))) {
            return "double"
        }

        return ""
    }

    private fun isNumericType(type: String): Boolean {
        return type in listOf("int", "long", "short", "byte", "float", "double", "char")
    }

    private fun getTypeFromParameter(varName: String): String {

        // 这里原来有一条：在 main 里，只要变量名是第一个参数寄存器 (rdi)，
        // 就一律当成 String[] args。rdi 只在方法入口那一刻装着 args，
        // 之后是通用寄存器，被反复复用；而走到这里说明这个变量的值已经跟丢了，
        // 跟丢了就不能声称它还是 args。这条会让任何一处认不出的 rdi 读取
        // 变成 args.length / args[N] —— 在根本不使用命令行参数的程序里
        // 凭空造出一个参数数组，比缺内容更危险。

        val param = method.getParameter(varName) ?: return ""
        return param.type
    }

    fun getVariable(varName: String): IVariable? {
        return this.variables[varName]
    }

    private fun analyzeCondition(condition: Expression): Expression {

        if (condition.items.size == 3 && (condition.items[1] == Operators.EQUAL || condition.items[1] == Operators.NOT_EQUAL) && NumberUtils.equalsInt(
                condition.items[2],
                0
            )
        ) {
            if (condition.items[0] is Expression) {
                val expr = condition.items[0] as Expression
                if (expr.items.size == 3) {
                    if (expr.items[0].toString() == expr.items[2].toString() && expr.items[1] == Operators.AND) {
                        val newItems = ArrayList<Any>()
                        newItems.add(expr.items[0])
                        newItems.add(condition.items[1])
                        newItems.add(0)
                        return Expression(newItems)
                    }
                }

            }
        }

        return condition
    }

    private fun renameInstances() {
        var sequence = 0
        // 按类型计数，用于生成如 str1, str2, list1 等有语义的变量名
        val typeCounters = HashMap<String, Int>()

        for (instance in this.instances.values()) {

            // 参数特殊处理
            if (instance.parameter && this.method.javaMain && this.method.analyzer.paramRegisters.first() == instance.name) {
                instance.name = "args"
                continue
            }

            if (instance.parameter) {
                val paramName = inferParamName(instance.type, typeCounters)
                if (paramName != null) {
                    instance.name = paramName
                    continue
                }
            }

            // 根据类型推断变量名
            val inferredName = inferVarNameFromType(instance.type, typeCounters)
            if (inferredName != null) {
                instance.name = inferredName
            } else {
                instance.name = "var_${++sequence}"
            }
        }
    }

    /**
     * 根据类型推断参数名
     */
    private fun inferParamName(type: String, counters: HashMap<String, Int>): String? {
        if (type.isBlank()) return null

        val baseName = when {
            type.endsWith("[]") -> "arr"
            type.contains("String") -> "str"
            type.contains("List") || type.contains("Collection") -> "list"
            type.contains("Map") -> "map"
            type.contains("Set") -> "set"
            type == "int" || type == "long" || type == "short" || type == "byte" -> "n"
            type == "double" || type == "float" -> "d"
            type == "boolean" -> "flag"
            type == "char" -> "ch"
            else -> return null
        }

        val count = counters.getOrDefault(baseName, 0) + 1
        counters[baseName] = count
        return if (count == 1) baseName else "$baseName$count"
    }

    /**
     * 根据类型推断变量名
     */
    private fun inferVarNameFromType(type: String, counters: HashMap<String, Int>): String? {
        if (type.isBlank()) return null

        val baseName = when {
            type.endsWith("[]") -> {
                val elementType = type.removeSuffix("[]")
                val shortType = elementType.substringAfterLast('.')
                shortType.lowercase() + "Arr"
            }
            type.contains("String") -> "str"
            type.contains("StringBuilder") -> "sb"
            type.contains("List") -> "list"
            type.contains("Map") -> "map"
            type.contains("Set") -> "set"
            type.contains("Iterator") -> "iter"
            type.contains("Stream") -> "stream"
            type.contains("Optional") -> "opt"
            type.contains("Logger") -> "logger"
            type.contains("Exception") || type.contains("Error") -> "ex"
            type.contains("InputStream") -> "in"
            type.contains("OutputStream") -> "out"
            type.contains("Reader") -> "reader"
            type.contains("Writer") -> "writer"
            type.contains("File") || type.contains("Path") -> "path"
            type == "int" || type == "java.lang.Integer" -> "i"
            type == "long" || type == "java.lang.Long" -> "l"
            type == "double" || type == "java.lang.Double" -> "d"
            type == "float" || type == "java.lang.Float" -> "f"
            type == "boolean" || type == "java.lang.Boolean" -> "flag"
            type == "char" || type == "java.lang.Character" -> "ch"
            type == "byte" || type == "java.lang.Byte" -> "b"
            type == "short" || type == "java.lang.Short" -> "s"
            else -> {
                // 使用类型简称的首字母小写
                val shortName = type.substringAfterLast('.')
                if (shortName.length > 1) {
                    shortName[0].lowercase() + shortName.substring(1)
                } else {
                    return null
                }
            }
        }

        val count = counters.getOrDefault(baseName, 0) + 1
        counters[baseName] = count
        return if (count == 1) baseName else "$baseName$count"
    }
}
