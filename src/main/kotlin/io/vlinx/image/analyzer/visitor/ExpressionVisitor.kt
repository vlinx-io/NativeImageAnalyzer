package io.vlinx.image.analyzer.visitor

import io.vlinx.image.analyzer.Messages
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.comm.Client
import io.vlinx.image.analyzer.constants.Constants
import io.vlinx.image.analyzer.constants.Keys
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.data.instance.*
import io.vlinx.image.analyzer.parser.c.CBaseVisitor
import io.vlinx.image.analyzer.parser.c.CParser
import io.vlinx.image.analyzer.pseudo.Block
import io.vlinx.image.analyzer.util.ExpressionUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.image.analyzer.visitor.model.expression.*
import org.antlr.v4.runtime.tree.TerminalNode


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

// 这里管数据流，BlockVisitor管控制流

// 从上往下的分解，从下往上的汇总
class ExpressionVisitor(private val blockVisitor: BlockVisitor, private val currentBlock: Block) :
    CBaseVisitor<Expression>() {


    private val paramRegisters = mutableListOf(
        "rdi", "rsi", "rdx", "rcx", "r8", "r9"
    )

    // 这里把Expression的CTX转换成可直接使用一个个语句

    override fun visitExpressionStatement(ctx: CParser.ExpressionStatementContext): Expression {
        return visitExpression(ctx.expression())
    }

    //    expression
//    : assignmentExpression (',' assignmentExpression)*
    override fun visitExpression(ctx: CParser.ExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            // TerminalNode一定是,
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                // 如果是ctx， 类型一定是CParser.AssignmentExpressionContext
                expressions.add(visitAssignmentExpression(item as CParser.AssignmentExpressionContext))
            }
        }

        // 如果只有一个表达式，直接返回
        if (expressions.size == 1) {
            return expressions[0]
        }

        return TopExpression(expressions, operators)
    }


    /*
     第2种才是真正的赋值语句
     assignmentExpression
     : conditionalExpression
     | unaryExpression assignmentOperator assignmentExpression
     | DigitSequence // for
     ;
      */
    override fun visitAssignmentExpression(ctx: CParser.AssignmentExpressionContext): Expression {

        // 只有在这里才会发生赋值的变化
        if (ctx.assignmentOperator() != null) {
            // 赋值语句的左边一定是一个一元操作符

            // 左边一定可以转换成IdentifierExpression
            var left = visitUnaryExpression(ctx.unaryExpression())

            if (left is ParenExpression) {
                left = ExpressionUtils.removeParen(left)
            }

            val right = ExpressionUtils.removeParen(visitAssignmentExpression(ctx.assignmentExpression()))
            val operator = ctx.assignmentOperator().text

            val assignExpr = AssignmentExpression(
                left,
                right,
                operator
            )

            if (left is InstanceExpression) {
                if (left.value is UnknownInstanceInfo) {
                    assignExpr.removable = true
                }
            }

            var rightValue: Any? = null

            when (right) {
                is IdentifierFieldExpression -> {
                    val mainInstance = currentBlock.varTable[right.identifier]
                    if (mainInstance !is InstanceInfo) {
                        throw AnalyzerException("Invalid IdentifierFieldExpression")
                    }

                    rightValue = if (mainInstance.className.startsWith("[")) {
                        ArrayItemInstanceInfo(mainInstance, right.offset, mainInstance.className.substring(1))
                    } else {
                        InstanceFieldInfo(mainInstance, right.offset, "")
                    }
                }

                is IdentifierExpression -> {
                    rightValue = currentBlock.varTable[right.identifier]
                }

                is InstanceExpression -> {
                    rightValue = right.value
                }

                is ConstantExpression -> {
                    rightValue = right.constant
                }

                is CallExpression -> {
                    rightValue = RetInstanceInfo(System.currentTimeMillis().toString(), right.retType)
                }
            }

            if (rightValue is UnknownInstanceInfo) {
                assignExpr.removable = true
            }

            if (left is IdentifierExpression) {

                when (operator) {
                    "=" -> {
                        if (rightValue != null) {
                            currentBlock.varTable[left.identifier] = rightValue
                        } else {
                            currentBlock.varTable[left.identifier] = UnknownInstanceInfo(right.toString())
                        }
                    }

                    "*=" -> {
                        val expr = MultiplicativeExpression(
                            listOf(left, right),
                            listOf("*")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    "/=" -> {
                        val expr = MultiplicativeExpression(
                            listOf(left, right),
                            listOf("/")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    "+=" -> {
                        val expr = AdditiveExpression(
                            listOf(left, right),
                            listOf("+")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    "-=" -> {
                        val expr = AdditiveExpression(
                            listOf(left, right),
                            listOf("-")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    ">>=" -> {
                        if (left is IdentifierExpression && right is ConstantExpression && right.constant == "5") {
                            val value = currentBlock.varTable[left.identifier]
                            if (value is InstanceInfo) {
                                assignExpr.removable = true
                            }
                        }

                        if (!assignExpr.removable) {
                            val expr = ShiftExpression(
                                listOf(left, right),
                                listOf(">>")
                            )
                            currentBlock.varTable[left.identifier] = expr
                        }
                    }

                    "<<=" -> {
                        if (left is InstanceInfo && right is ConstantExpression && right.constant == "3") {
                            val value = currentBlock.varTable[left.identifier]
                            if (value is InstanceInfo) {
                                assignExpr.removable = true
                            }
                        }

                        if (!assignExpr.removable) {
                            val expr = ShiftExpression(
                                listOf(left, right),
                                listOf("<<")
                            )

                            currentBlock.varTable[left.identifier] = expr
                        }
                    }

                    "&=" -> {
                        val expr = AndExpression(
                            listOf(left, right),
                            listOf("&")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    "|=" -> {
                        val expr = InclusiveOrExpression(
                            listOf(left, right),
                            listOf("|")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }

                    "^=" -> {
                        val expr = ExclusiveOrExpression(
                            listOf(left, right),
                            listOf("^")
                        )
                        currentBlock.varTable[left.identifier] = expr
                    }


                    else -> {
                        throw AnalyzerException("Invalid assignment operator: $operator")
                    }

                }
            }


            return assignExpr
        } else {
            return visitConditionalExpression(ctx.conditionalExpression())
        }

    }

    override fun visitConditionalExpression(ctx: CParser.ConditionalExpressionContext): Expression {

        return if (ctx.Question() != null) {
            ConditionalExpression(
                visitLogicalOrExpression(ctx.logicalOrExpression()),
                visitExpression(ctx.expression()),
                visitConditionalExpression(ctx.conditionalExpression())
            )
        } else {
            visitLogicalOrExpression(ctx.logicalOrExpression())
        }

    }

    override fun visitLogicalOrExpression(ctx: CParser.LogicalOrExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitLogicalAndExpression(item as CParser.LogicalAndExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return LogicalOrExpression(expressions, operators)
    }

    override fun visitLogicalAndExpression(ctx: CParser.LogicalAndExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitInclusiveOrExpression(item as CParser.InclusiveOrExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return LogicalAndExpression(expressions, operators)
    }

    override fun visitInclusiveOrExpression(ctx: CParser.InclusiveOrExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitExclusiveOrExpression(item as CParser.ExclusiveOrExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return InclusiveOrExpression(expressions, operators)
    }

    override fun visitExclusiveOrExpression(ctx: CParser.ExclusiveOrExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitAndExpression(item as CParser.AndExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return ExclusiveOrExpression(expressions, operators)
    }

    override fun visitAndExpression(ctx: CParser.AndExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitEqualityExpression(item as CParser.EqualityExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return AndExpression(expressions, operators)
    }

    override fun visitEqualityExpression(ctx: CParser.EqualityExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitRelationalExpression(item as CParser.RelationalExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return EqualityExpression(expressions, operators)
    }

    override fun visitRelationalExpression(ctx: CParser.RelationalExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitShiftExpression(item as CParser.ShiftExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return RelationalExpression(expressions, operators)
    }

    override fun visitShiftExpression(ctx: CParser.ShiftExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            } else {
                expressions.add(visitAdditiveExpression(item as CParser.AdditiveExpressionContext))
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return ShiftExpression(expressions, operators)
    }

    private fun handleWithBiasRegister(
        expressions: List<Expression>,
        operators: List<String>,
        ctx: CParser.AdditiveExpressionContext
    ): Expression {

        if (operators.size == 1) {
            // 默认r14在第一个
            val valueExpr = expressions[1]

            if (valueExpr is ConstantExpression) {
                val offset = NumberUtils.toLong(valueExpr.constant)
                // 这里要让它必然可读取
                val heapDataInfo = blockVisitor.method.binaryFile.getInstanceFromHeap(offset)
                val instance = if (heapDataInfo == null) {
                    UnknownInstanceInfo(offset)
                } else {
                    heapDataInfo.value as InstanceInfo
                }

                return InstanceExpression(instance)
            }

            if (valueExpr is IdentifierExpression) {
                // 如果是identifier，即r14+rdi，直接返回rdi
                return valueExpr
            }

            // r14 + rsi*8这种情况, 还是直接返回rsi
            if (valueExpr is MultiplicativeExpression) {
                if (valueExpr.operators.size == 1) {
                    val expr0 = valueExpr.expressions[0]
                    val expr1 = valueExpr.expressions[1]
                    val operator = valueExpr.operators[0]

                    if (expr0 is IdentifierExpression && expr1 is ConstantExpression && expr1.constant == "8" && operator == "*") {
                        return expr0
                    }
                }
            }

            throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)

        }
        // r14 + xx + xx  这种情况，可以判断是访问某个对象的字段
        else if (operators.size == 2) {
            // 假设这个必然是identifier expression
            var valueExpr = expressions[1]

            if (valueExpr is MultiplicativeExpression) {
                if (valueExpr.operators.size == 1) {
                    val expr0 = valueExpr.expressions[0]
                    val expr1 = valueExpr.expressions[1]
                    val operator = valueExpr.operators[0]

                    if (expr0 is IdentifierExpression && expr1 is ConstantExpression && expr1.constant == "8" && operator == "*") {
                        valueExpr = expr0
                    }
                }
            }

            val fieldExpr = expressions[2]
            // 必然可以发生这种转换
            return IdentifierFieldExpression(valueExpr as IdentifierExpression, fieldExpr)
        }


        throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)
    }

    private fun handleWithoutBiasRegister(
        expressions: List<Expression>,
        operators: List<String>,
        ctx: CParser.AdditiveExpressionContext
    ): Expression {

        // rdi + xx 这种情况
        if (operators.size == 1 && expressions[0] is IdentifierExpression) {
            val identifier = (expressions[0] as IdentifierExpression).identifier

            //只有确定是InstanceInfo，才能是IdentifierFieldExpression
            val value = currentBlock.varTable[identifier]
            if (value is InstanceInfo) {
                return IdentifierFieldExpression(expressions[0] as IdentifierExpression, expressions[1])
            }
        }

        // 普通的加法表达式
        return AdditiveExpression(expressions, operators)
    }

    // 最多的文章是在这里做
    override fun visitAdditiveExpression(ctx: CParser.AdditiveExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is CParser.MultiplicativeExpressionContext) {
                expressions.add(visitMultiplicativeExpression(item))
            } else {
                operators.add(item.text)
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        // 如果包含减号，那一定是正常的减号表达式，或者其他特殊的寄存器，那一定是一个表达式本身
        if (operators.contains("-") || ctx.text.contains("rsp") || ctx.text.contains("r15")) {
            return AdditiveExpression(expressions, operators)
        }

        val r14Expr = IdentifierExpression("r14")
        var r14Found = false
        for (expr in expressions) {
            if (r14Expr == expr) {
                r14Found = true
                break
            }
        }

        return if (r14Found) {
            handleWithBiasRegister(expressions, operators, ctx)
        } else {
            handleWithoutBiasRegister(expressions, operators, ctx)
        }

    }

    override fun visitMultiplicativeExpression(ctx: CParser.MultiplicativeExpressionContext): Expression {
        val expressions = mutableListOf<Expression>()
        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is CParser.CastExpressionContext) {
                expressions.add(visitCastExpression(item))
            } else {
                operators.add(item.text)
            }
        }

        if (expressions.size == 1) {
            return expressions[0]
        }

        return MultiplicativeExpression(expressions, operators)
    }

    override fun visitCastExpression(ctx: CParser.CastExpressionContext): Expression {
        // svm 逆向分析中应该没有类型转换的事情
        if (ctx.unaryExpression() != null) {
            return visitUnaryExpression(ctx.unaryExpression())
        }

        throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)
    }


    //unaryExpression
    //    : ('++' | '--' | 'sizeof')* (
    //        postfixExpression
    //        | unaryOperator castExpression
    //        | ('sizeof' | '_Alignof') '(' typeName ')'
    //        | '&&' Identifier // GCC extension address of label
    //    )
    //    ;


    // unaryOperator
    //    : '&'
    //    | '*'
    //    | '+'
    //    | '-'
    //    | '~'
    //    | '!'
    //    ;
    override fun visitUnaryExpression(ctx: CParser.UnaryExpressionContext): Expression {

        val operators = mutableListOf<String>()

        for (item in ctx.children) {
            if (item is TerminalNode) {
                operators.add(item.text)
            }
        }

        val mainExpression = if (ctx.postfixExpression() != null) {
            visitPostfixExpression(ctx.postfixExpression())
        } else if (ctx.castExpression() != null) {
            // *(rdi + 8)这种情况，就直接忽略前面的*
            val operator = ctx.unaryOperator().text
            val castExpression = visitCastExpression(ctx.castExpression())

            // 有指针无指针当作相同的处理
            if (operator == "*") {
                return castExpression
            }

            UnaryExpression(operator, castExpression)
        } else {
            throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)
        }

        if (!ctx.PlusPlus().isNullOrEmpty()) {
            return PrefixSelfExpression("++", mainExpression)
        }

        if (!ctx.MinusMinus().isNullOrEmpty()) {
            return PrefixSelfExpression("--", mainExpression)
        }

        return mainExpression
    }

    private fun getFuncAddr(funcName: String): Long {
        val regex = Regex("fcn_([0-9a-fA-F]+)")
        val matchResult = regex.find(funcName)
        val value = matchResult?.groups?.get(1)?.value!!
        return NumberUtils.toLong("0x$value")
    }

    private fun doLookupMethod(method: Method, className: String): Map<String, Any?> {
        // 优先使用 SVM 元数据映射
        val svmInfo = method.binaryFile.svmMapping().getMethodInfo(method.addr)
        if (svmInfo != null) {
            return mapOf(
                Keys.TARGET to "${svmInfo.qualifiedName}():void",
                Keys.DISTANCE to 0.0,
                Keys.TIME to 0.0,
                Keys.STATIC to false
            )
        }

        // SVM 无映射时回退到远程 lookup 服务
        if (className.isBlank()) {
            var result =
                Client.lookupMethodName(method, className) ?: throw AnalyzerException(Messages.LOOKUP_METHOD_ERROR)
            var distance = result[Keys.DISTANCE].toString().toDouble()

            if (distance > Constants.METHOD_LOOKUP_DISTANCE_THRESHOLD) {
                result =
                    Client.lookupMethodName(method, "", true) ?: throw AnalyzerException(Messages.LOOKUP_METHOD_ERROR)
                distance = result[Keys.DISTANCE].toString().toDouble()
                if ((distance) > Constants.METHOD_LOOKUP_DISTANCE_THRESHOLD) {
                    result = Client.lookupMethodName(method) ?: throw AnalyzerException(Messages.LOOKUP_METHOD_ERROR)
                }
            }

            return result
        } else {
            return Client.lookupMethodName(method, "") ?: throw AnalyzerException(Messages.LOOKUP_METHOD_ERROR)
        }
    }

    private fun lookupMethodInfo(
        funcName: String,
        argsExpr: ArgumentListExpression,
    ): CallExpression? {
        val addr = getFuncAddr(funcName)
        val method = blockVisitor.method.binaryFile.getMethod(addr, false) ?: return null

        // 优先使用 SVM 元数据映射（无需远程 lookup 服务）
        val svmInfo = blockVisitor.method.binaryFile.svmMapping().getMethodInfo(addr)
        if (svmInfo != null) {
            val qualifiedName = svmInfo.qualifiedName

            if (skipMethodNames.contains(qualifiedName)) {
                currentBlock.removable = true
            }

            // SVM 只提供类名和方法名，不提供参数类型/返回类型
            // 直接使用已有的参数表达式
            return CallExpression(
                qualifiedName,
                argsExpr,
                "",  // 返回类型未知
                MethodInfo(svmInfo.className, svmInfo.methodName, "", false, listOf(), 0.0, 0.0),
            )
        }

        // SVM 无映射时回退到远程 lookup 服务
        val result: Map<String, Any?>

        try {

        if (argsExpr.args.isNotEmpty()) {
            val firstArg = argsExpr.args[0]
            var instance: InstanceInfo? = null

            if (firstArg is IdentifierExpression) {
                val value = currentBlock.varTable[firstArg.identifier]
                if (value is InstanceInfo) {
                    instance = value
                }
            } else if (firstArg is InstanceExpression) {
                instance = firstArg.value
            }

            result = if (instance != null) {
                val className = if (instance is ClassInstanceInfo) {
                    instance.name
                } else {
                    instance.className
                }

                doLookupMethod(method, className)
            } else {
                doLookupMethod(method, "")
            }
        } else {
            result = doLookupMethod(method, "")
        }

        } catch (_: Throwable) {
            // Lookup service unavailable, return null to use raw function name
            return null
        }

        if (result.isEmpty()) {
            return null
        }

        val distance = result[Keys.DISTANCE].toString().toDouble()
        if (distance > Constants.METHOD_LOOKUP_DISTANCE_THRESHOLD) {
            return null
        }

        val target = result[Keys.TARGET].toString().split(":")
        if (target[0] == Messages.NOT_FOUND) {
            return null
        }

        val methodInfo = parseMethodInfo(result)
        val args = mutableListOf<Expression>()

        if (skipMethodNames.contains("${methodInfo.clazz}.${methodInfo.name}")) {
            currentBlock.removable = true
        }

        if (argsExpr.args.isEmpty()) {
            // TODO 堆栈传参数的情况，这里假设所有参数都是寄存器
            for (i in 0 until methodInfo.params.size) {
                val param = IdentifierExpression(paramRegisters[i])
                args.add(param)
            }
        } else {
            if (argsExpr.args.size >= methodInfo.params.size) {
                for (i in methodInfo.params.indices) {
                    args.add(argsExpr.args[i])
                }
            } else {
                for (i in 0 until argsExpr.args.size) {
                    args.add(argsExpr.args[i])
                }

                // TODO 堆栈传参数的情况，这里假设所有参数都是寄存器
                for (i in argsExpr.args.size until methodInfo.params.size) {
                    args.add(IdentifierExpression(paramRegisters[i]))
                }
            }
        }

        return CallExpression(
            methodInfo.clazz + "." + methodInfo.name,
            ArgumentListExpression(args),
            methodInfo.retType,
            methodInfo,
        )
    }

    // methodName中包含了参数信息，例如：java.io.PrintStream.print(int)
    private fun parseMethodInfo(result: Map<String, Any?>): MethodInfo {

        // 返回的值为：java.io.PrintStream.writeln(java.lang.String):void
        val target = result[Keys.TARGET].toString().split(":")
        // fullMethodName为：java.io.PrintStream.writeln(java.lang.String)
        val fullMethodName = target[0]
        // retType为：void
        val retType = target[1]

        val distance = result[Keys.DISTANCE].toString().toDouble()
        val lookupTime = result[Keys.TIME].toString().toDouble()
        val static = result[Keys.STATIC].toString().toBoolean()

        // methodName 为：java.io.PrintStream.writeln
        var methodName = fullMethodName.split("(")[0]

        // 从fullMethodName中解析出参数类型
        val str = fullMethodName.split("(")[1].removeSuffix(")")
        val paramTypes = str.split(",").map { it.trim() }.toMutableList()

        val clazz = methodName.substring(0, methodName.lastIndexOf("."))
        methodName = methodName.removePrefix("$clazz.")

        // 解析出方法的类名
        if (!static) {
            paramTypes.add(0, clazz)
        }

        return MethodInfo(clazz, methodName, retType, static, paramTypes, distance, lookupTime)
    }

    // 数组的调用与函数的调用在PostfixExpression中
    override fun visitPostfixExpression(ctx: CParser.PostfixExpressionContext): Expression {
        // 函数调用
        if (ctx.LeftParen().isNotEmpty()) {
            val funcName = ctx.primaryExpression().Identifier().text
            val argsExpr = if (!ctx.argumentExpressionList().isNullOrEmpty()) {
                visitArgumentExpressionList(ctx.argumentExpressionList(0))
            } else {
                ArgumentListExpression(listOf())
            }

            val result = lookupMethodInfo(funcName, argsExpr)
            if (result != null) {
                return result
            }

            return CallExpression(funcName, argsExpr, "", null)
        }

        // vlx_data[0x00000] 这种情况
        if (ctx.LeftBracket().isNotEmpty()) {
            val primaryExpr = visitPrimaryExpression(ctx.primaryExpression())
            if (primaryExpr is IdentifierExpression && primaryExpr.identifier == "vlx_data") {
                // 必然要可以转换为ConstantExpression
                val offsetExpr = visitExpression(ctx.expression(0)) as ConstantExpression
                val offset = NumberUtils.toLong(offsetExpr.constant)
                val heapDataInfo = blockVisitor.method.binaryFile.getInstanceFromHeap(offset.toInt())
                // 如果读不出来，这就是一个常量
                if (heapDataInfo?.value == null) {
                    return ConstantExpression(offset.toString())
                }

                // 必须要让它必然是InstanceInfo
                return InstanceExpression(heapDataInfo.value as InstanceInfo)
            }
        }

        if (ctx.PlusPlus().isNotEmpty()) {
            return PostSelfExpression("++", visitPrimaryExpression(ctx.primaryExpression()))
        }

        if (ctx.MinusMinus().isNotEmpty()) {
            return PostSelfExpression("--", visitPrimaryExpression(ctx.primaryExpression()))
        }

        if (ctx.primaryExpression() != null) {
            return visitPrimaryExpression(ctx.primaryExpression())
        }

        // paren 括号
        // bracket 中括号
        // brace 大括号
//        if (ctx.left) {
//
//        }

        throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)
    }


    override fun visitArgumentExpressionList(ctx: CParser.ArgumentExpressionListContext): ArgumentListExpression {

        val list = mutableListOf<Expression>()

        for (arg in ctx.assignmentExpression()) {
            list.add(visitAssignmentExpression(arg))
        }

        return ArgumentListExpression(list)

    }

    override fun visitPrimaryExpression(ctx: CParser.PrimaryExpressionContext): Expression {

        if (ctx.Identifier() != null) {
            return IdentifierExpression(ctx.Identifier().text)
        }

        if (ctx.Constant() != null) {
            return ConstantExpression(ctx.text)
        }

        if (ctx.StringLiteral().isNotEmpty()) {
            return StringExpression(ctx.text)
        }

        if (ctx.LeftParen() != null) {
            return ParenExpression(visitExpression(ctx.expression()))
        }

        throw AnalyzerException(Messages.UNRESOLVED_EXPRESSION + ": " + ctx.text)
    }
}

val skipMethodNames: List<String>
    get() = listOf(
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewOutOfBoundsExceptionWithArgs",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNegativeArraySizeException",
        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewIllegalArgumentExceptionWithArgs",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewAssertionErrorNullary",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArrayStoreException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArithmeticException",
        "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewDivisionByZeroException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewIntrinsicOutOfBoundsException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastExceptionWithArgs",
        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
        "com.oracle.svm.core.jdk.NativeLibrarySupport.getImageDirectory",
        "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters",
        "java.util.ImmutableCollections\$AbstractImmutableCollection.add",
        "java.util.concurrent.locks.AbstractQueuedSynchronizer.signalNext",
        "java.nio.charset.CoderResult.malformedForLength",
        "java.util.concurrent.locks.ReentrantLock\$NonfairSync",
        "java.lang.invoke.VarHandle\$1.apply"
    )