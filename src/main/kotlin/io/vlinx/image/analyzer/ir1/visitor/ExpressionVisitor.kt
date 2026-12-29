package io.vlinx.image.analyzer.ir1.visitor

import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo
import io.vlinx.image.analyzer.ir0.variable.Variable
import io.vlinx.image.analyzer.parser.statement.StatementBaseVisitor
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.parser.statement.StatementParser
import io.vlinx.image.analyzer.parser.statement.StatementParser.*
import io.vlinx.image.analyzer.meta.Operators
import io.vlinx.image.analyzer.ir1.analysis.IR1Analyzer
import io.vlinx.image.analyzer.ir1.analysis.Expression
import io.vlinx.image.analyzer.ir1.variable.UnresolvedVariable
import io.vlinx.image.analyzer.util.NumberUtils
import org.antlr.v4.runtime.tree.TerminalNode


/**
 * @author vlinx <vlinx@vlinx.io>
 * @create 2023-02-07
 * @version 1.0.0
 */

open class ExpressionVisitor<T>(
    val analyzer: IR1Analyzer
) :
    StatementBaseVisitor<Any>() {

    fun process(ctx: ExprContext): Expression {
        val value = visitExpr(ctx)
        if (value !is Expression) {
            val items = ArrayList<Any>()
            items.add(value)
            return Expression(items)
        }

        return value
    }

    fun visitExpr(ctx: StatementParser.ExprContext): Any {

        when (ctx) {
            is TheVariableContext -> {
                return visitTheVariable(ctx)
            }

            is TheOperandContext -> {
                return visitTheOperand(ctx)
            }

            is XorContext -> {
                return visitXor(ctx)
            }

            is MultiOrDivContext -> {
                return visitMultiOrDiv(ctx)
            }

            is LogicAndOrOrContext -> {
                return visitLogicAndOrOr(ctx)
            }

            is ShiftContext -> {
                return visitShift(ctx)
            }

            is AddOrSubContext -> {
                return visitAddOrSub(ctx)
            }

            is ParenthesesContext -> {
                return visitParentheses(ctx)
            }

            is LogicNotContext -> {
                return visitLogicNot(ctx)
            }

            is EqualityContext -> {
                return visitEquality(ctx)
            }

            is InequalityContext -> {
                return visitInequality(ctx)
            }
        }

        throw Exception("Parse ${ctx.text} error")
    }

    override fun visitVariable(ctx: StatementParser.VariableContext): Any {
        analyzer.getVariable(Variable.getLocation(ctx.text))?.let { return it }
        return UnresolvedVariable("", ctx.text)
    }

    override fun visitOperand(ctx: StatementParser.OperandContext): Any {
        // 这里需要把Operand转换成各种类型

        when (val targetCtx = ctx.children[0]) {
            is NumberContext -> {
                return visitNumber(targetCtx)
            }

            is InstanceContext -> {
                return visitInstance(targetCtx)
            }

            is ClassInstanceContext -> {
                return visitClassInstance(targetCtx)
            }

            is DescriptorArrayContext -> {
                return visitDescriptorArray(targetCtx)
            }

            is TerminalNode -> {
                if (ctx.start.type == StatementLexer.STRING) {
                    // 字面量文本是 IR0 转义过的, 还原成字符再包, 否则 toString 再转义一次
                    return StringInstanceInfo(0L, 0L, "", io.vlinx.image.analyzer.util.StringUtils.unescapeSequences(
                        targetCtx.symbol.text.removePrefix("\"").removeSuffix("\"")))
                }

                if (ctx.start.type == StatementLexer.RET_VALUE) {
                    val seq = NumberUtils.toInt(ctx.start.text.removePrefix("ret_"))
                    return analyzer.method.getRetValue(seq)!!
                }

                if (ctx.start.type == StatementLexer.TLAB_VAR) {
                    return UnresolvedVariable("", ctx.text)
                }

                if (ctx.start.type == StatementLexer.SP_VAR) {
                    return UnresolvedVariable("", ctx.text)
                }

                return targetCtx.symbol.text
            }
        }


        throw Exception("Parse operand error ${ctx.text}")
    }

    override fun visitNumber(ctx: NumberContext): Any {
        var token = ctx.start
        var negative = false
        if (token.type == StatementLexer.SUB) {
            token = ctx.stop
            negative = true
        }

        var num = when (token.type) {
            StatementLexer.INT -> {
                val n = NumberUtils.toLong(token.text)
                if (n < Int.MAX_VALUE && n > Int.MIN_VALUE) {
                    n.toInt()
                }
                n
            }

            StatementLexer.HEX -> {
                // TODO HEX是否可以直接当作long处理
                val n = NumberUtils.toLong(token.text)
                if (n < Int.MAX_VALUE && n > Int.MIN_VALUE) {
                    n.toInt()
                }
                n
            }

            StatementLexer.FLOAT -> {
                val n = NumberUtils.toDouble(token.text)
                if (n < Float.MAX_VALUE && n > Float.MIN_VALUE) {
                    n.toFloat()
                }
                return n
            }

            else -> {
                throw Exception("Invalid number ${token.text}")
            }
        }

        if (negative) {
            num = 0 - num
        }
        return num

    }

    override fun visitInstance(ctx: InstanceContext): Any {
        val addr = visitAddr(ctx.addr())
        return analyzer.method.binaryFile.getInstanceFromHeap(addr as Long)!!.value
    }

    override fun visitClassInstance(ctx: ClassInstanceContext): Any {
        val index = NumberUtils.toInt(ctx.INT().text)
        val name = ctx.text.removeSuffix("_$index").removeSuffix("}").removePrefix("Class{")
        return analyzer.method.binaryFile.getClassInstance(name, index)!!
    }

    override fun visitAddr(ctx: AddrContext): Any {
        return NumberUtils.toLong(ctx.text)
    }

    override fun visitAddOrSub(ctx: AddOrSubContext): Any {
        val items = ArrayList<Any>()

        addItem(visitExpr(ctx.left), items)
        if (ctx.operator.type == StatementLexer.ADD) addItem(Operators.ADD, items) else addItem(Operators.SUB, items)
        addItem(visitExpr(ctx.right), items)

        return Expression(items)

    }

    override fun visitXor(ctx: XorContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        addItem(Operators.XOR, items)
        addItem(visitExpr(ctx.right) as Expression, items)
        return Expression(items)
    }

    override fun visitMultiOrDiv(ctx: MultiOrDivContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        if (ctx.operator.type == StatementLexer.MUL) addItem(Operators.MUL, items) else addItem(Operators.DIV, items)
        addItem(visitExpr(ctx.right), items)
        return Expression(items)
    }

    override fun visitLogicAndOrOr(ctx: LogicAndOrOrContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        if (ctx.operator.type == StatementLexer.AND) addItem(Operators.AND, items) else addItem(Operators.OR, items)
        addItem(visitExpr(ctx.right), items)
        return Expression(items)
    }

    override fun visitLogicNot(ctx: LogicNotContext): Any {
        val items = ArrayList<Any>()
        addItem(Operators.NOT, items)
        return Expression(items)
    }

    override fun visitShift(ctx: ShiftContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        if (ctx.operator.type == StatementLexer.SHL) addItem(Operators.SHL, items) else addItem(Operators.SHR, items)
        addItem(visitExpr(ctx.right), items)
        return Expression(items)
    }

    override fun visitParentheses(ctx: ParenthesesContext): Any {
        val items = ArrayList<Any>()
        addItem(Operators.LBRA, items)
        addItem(visitExpr(ctx.expr()), items)
        addItem(Operators.RBRA, items)
        return Expression(items)
    }

    override fun visitEquality(ctx: EqualityContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        addItem(Operators.EQUAL, items)
        addItem(visitExpr(ctx.right), items)
        return Expression(items)
    }

    override fun visitInequality(ctx: InequalityContext): Any {
        val items = ArrayList<Any>()
        addItem(visitExpr(ctx.left), items)
        when (ctx.operator.type) {
            StatementLexer.GT -> addItem(Operators.GT, items)
            StatementLexer.GTE -> addItem(Operators.GTE, items)
            StatementLexer.LT -> addItem(Operators.LT, items)
            StatementLexer.LTE -> addItem(Operators.LTE, items)
            StatementLexer.NOT_EQUAL -> addItem(Operators.NOT_EQUAL, items)
        }
        addItem(visitExpr(ctx.right), items)
        return Expression(items)
    }

    private fun addItem(value: Any, items: ArrayList<Any>) {
        items.add(value)
    }
}