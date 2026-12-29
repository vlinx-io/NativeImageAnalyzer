package io.vlinx.image.analyzer.visitor

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.exception.AnalyzerException
import io.vlinx.image.analyzer.ir0.analysis.data.instance.InstanceInfo
import io.vlinx.image.analyzer.ir0.analysis.data.instance.UnknownInstanceInfo
import io.vlinx.image.analyzer.parser.c.CBaseVisitor
import io.vlinx.image.analyzer.parser.c.CParser
import io.vlinx.image.analyzer.parser.c.CParser.BlockItemContext
import io.vlinx.image.analyzer.parser.c.CParser.ExpressionContext
import io.vlinx.image.analyzer.pseudo.*
import io.vlinx.image.analyzer.util.ExpressionUtils
import io.vlinx.image.analyzer.util.NumberUtils
import io.vlinx.image.analyzer.visitor.model.expression.*
import io.vlinx.image.analyzer.visitor.model.statement.ExpressionStatement
import io.vlinx.image.analyzer.visitor.model.statement.GotoStatement
import io.vlinx.image.analyzer.visitor.model.statement.JumpStatement
import io.vlinx.image.analyzer.visitor.model.statement.ReturnStatement
import org.antlr.v4.runtime.tree.TerminalNode
import java.util.*
import kotlin.collections.LinkedHashSet


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/4
 */

class BlockVisitor(val method: Method) : CBaseVisitor<Any?>() {
    private val rootBlock = Block(this)
    private val firstBlock = Block(this)

    private val scopeStack = Stack<Block>()
    val labeledBlocks = HashMap<String, LabeledBlock>()
    val lookupMethod = false
    private var currentBlock: Block

    private val labeledBlockInputVarTable = HashMap<String, HashMap<String, Any?>>()
    val gotoTargets = LinkedHashSet<String>()

    val removedBlocks = HashMap<String, List<Any?>>()

    init {
        currentBlock = firstBlock
        rootBlock.addBlock(currentBlock)
        this.scopeStack.push(rootBlock)
    }

    fun initVarTable(varTable: HashMap<String, Any?>) {
        this.rootBlock.varTable.putAll(varTable)
        this.firstBlock.varTable.putAll(varTable)
    }

    override fun visitExpressionStatement(ctx: CParser.ExpressionStatementContext): Any? {
        val expressionVisitor = ExpressionVisitor(this, currentBlock)
        val expression = expressionVisitor.visit(ctx)
        val stmt = ExpressionStatement(expression)
        stmt.removable = expression.removable

        if (stmt.toString().contains("r15") || stmt.toString().contains("rsp")) {
            stmt.removable = true
        }

        currentBlock.addStatement(stmt)
        return null
    }

    override fun visitJumpStatement(ctx: CParser.JumpStatementContext): Any? {
        var jumpWord = ""

        for (child in ctx.children) {
            if (child is TerminalNode) {
                jumpWord = child.text
            }
        }

        val stmt = if (ctx.Goto() != null) {
            GotoStatement(ctx.Identifier().text)
        } else if (ctx.Return() != null) {
            if (ctx.expression() == null) {
                ReturnStatement(null)
            } else {
                val exprVisitor = ExpressionVisitor(this, currentBlock)
                val expr = exprVisitor.visitExpression(ctx.expression())
                ReturnStatement(expr)
            }
        } else {
            JumpStatement(jumpWord)
        }

        currentBlock.addStatement(stmt)

        if (stmt is GotoStatement) {
            val label = stmt.label
            val varTable = HashMap<String, Any?>()
            varTable.putAll(currentBlock.varTable)
            labeledBlockInputVarTable[label] = varTable
        }

        return null
    }

    override fun visitSelectionStatement(ctx: CParser.SelectionStatementContext): Any? {
        if (ctx.If() != null) {
            visitIf(ctx)
        } else if (ctx.Switch() != null) {
            visitSwitch(ctx)
        }

        return null
    }

    override fun visitIterationStatement(ctx: CParser.IterationStatementContext): Any? {
        if (ctx.Do() != null) {
            visitDoWhile(ctx)
        } else if (ctx.While() != null) {
            visitWhile(ctx)
        } else if (ctx.For() != null) {
//            visitFor(ctx)
            throw AnalyzerException("Unsupport for loop")
        }

        return null
    }


    // 暂时先不考虑for
//    private fun visitFor(ctx: CParser.IterationStatementContext) {
//        val forBlock = ForBlock(ctx.forCondition(), this)
//        connectToCurrentBlock(forBlock)
//        setCurrentBlock(forBlock.loopBlock)
//        visitStatement(ctx.statement())
//        resetCurrentBlock()
//    }

    private fun visitDoWhile(ctx: CParser.IterationStatementContext) {
        val doWhileBlock = DoWhileBlock(getConditionExpr(ctx.expression()), this)
        checkConditionBlockRemovable(doWhileBlock, currentBlock)
        this.currentBlock.addBlock(doWhileBlock)
        doWhileBlock.loopBlock.varTable.putAll(currentBlock.varTable)
        this.scopeStack.push(currentBlock)
        this.scopeStack.push(doWhileBlock.loopBlock)
        this.currentBlock = doWhileBlock.loopBlock
        visitStatement(ctx.statement())
        this.scopeStack.pop()
        this.currentBlock = this.scopeStack.peek()
    }

    private fun visitWhile(ctx: CParser.IterationStatementContext) {
        val whileBlock = WhileBlock(getConditionExpr(ctx.expression()), this)
        checkConditionBlockRemovable(whileBlock, currentBlock)

        this.scopeStack.peek().addBlock(whileBlock)
        whileBlock.loopBlock.varTable.putAll(currentBlock.varTable)
        this.scopeStack.push(currentBlock)
        this.scopeStack.push(whileBlock.loopBlock)
        this.currentBlock = whileBlock.loopBlock
        visitStatement(ctx.statement())
        this.scopeStack.pop()
        this.currentBlock = this.scopeStack.peek()
    }

    private fun getConditionExpr(ctx: ExpressionContext): Expression {
        val expressionVisitor = ExpressionVisitor(this, currentBlock)
        return expressionVisitor.visit(ctx)
    }

    private fun checkStringOffsetRemovable(value: InstanceInfo, offset: Any?, block: ConditionBlock) {

    }

    private fun checkConditionBlockRemovable(block: ConditionBlock, currentBlock: Block) {
        val conditionExpr = block.condition

        if (conditionExpr.toString().contains("r15") || conditionExpr.toString()
                .contains("rsp") || conditionExpr.toString().contains("unknown@")
        ) {
            block.removable = true
            return
        }

        if (conditionExpr is OperationExpression) {
            val expr0 = ExpressionUtils.removeParen(conditionExpr.expressions[0])
            val expr1 = ExpressionUtils.removeParen(conditionExpr.expressions[1])

            if (expr0 is IdentifierExpression) {
                val value = currentBlock.varTable[expr0.identifier]

                if (expr0.identifier == "rbp" && value == null) {
                    block.removable = true
                    return
                }

                if (value is UnknownInstanceInfo) {
                    block.removable = true
                    return
                }
            }

            if (expr1 is IdentifierExpression) {
                val value = currentBlock.varTable[expr1.identifier]
                if (value is UnknownInstanceInfo) {
                    block.removable = true
                    return
                }
            }
        }

        if (conditionExpr is OperationExpression) {
            if (conditionExpr.operators.size == 1) {
                val expr0 = ExpressionUtils.removeParen(conditionExpr.expressions[0])
                val expr1 = ExpressionUtils.removeParen(conditionExpr.expressions[1])

                if (expr0 is IdentifierFieldExpression && expr1 is ConstantExpression) {
                    val mainId = expr0.value
                    val value = currentBlock.varTable[mainId.identifier]
                    if (value is InstanceInfo) {
                        if (value.className == "Ljava/lang/String;") {
                            try {
                                val offset = NumberUtils.toLong(expr0.offset)
                                if (offset == 0xcL) {
                                    block.removable = true
                                    return
                                }
                            } catch (t: Throwable) {
                                // ignore
                            }
                        }
                    }
                }

                if (expr0 is IdentifierExpression) {
                    if (expr0.identifier == "r14") {
                        block.removable = true
                        return
                    }
                }
                if (expr1 is IdentifierExpression) {
                    if (expr1.identifier == "r14") {
                        block.removable = true
                        return
                    }
                }
            }
        }

        return
    }

    private fun visitIf(ctx: CParser.SelectionStatementContext) {
        val conditionExpr = getConditionExpr(ctx.expression())

        val ifBlock = if (ctx.Else() == null) {
            IfBlock(conditionExpr, ThenBlock(this), null, this)
        } else {
            IfBlock(conditionExpr, ThenBlock(this), ElseBlock(this), this)
        }

        checkConditionBlockRemovable(ifBlock, currentBlock)

        this.currentBlock.addBlock(ifBlock)

        ifBlock.thenBlock.varTable.putAll(currentBlock.varTable)
        this.scopeStack.push(currentBlock)
        this.currentBlock = ifBlock.thenBlock
        this.scopeStack.push(ifBlock.thenBlock)
        visitStatement(ctx.statement(0))
        this.scopeStack.pop()
        this.currentBlock = this.scopeStack.pop()

        if (ctx.Else() != null) {
            this.scopeStack.push(currentBlock)
            this.currentBlock = ifBlock.elseBlock!!
            this.scopeStack.push(ifBlock.elseBlock)
            visitStatement(ctx.statement(1))
            this.scopeStack.pop()
            this.currentBlock = this.scopeStack.pop()
        }
    }

    private fun visitSwitch(ctx: CParser.SelectionStatementContext) {

        val switchBlock = SwitchBlock(getConditionExpr(ctx.expression()), this)
        connectToPeekBlock(switchBlock)

        val compoundStmtCtx = ctx.statement(0)

        for (item in compoundStmtCtx.children) {
            val caseBlock = CaseBlock(this)
            switchBlock.cases.add(caseBlock)
            caseBlock.varTable.putAll(currentBlock.varTable)
            this.scopeStack.push(currentBlock)
            this.currentBlock = caseBlock
            this.scopeStack.push(caseBlock)
            visitBlockItem(item as BlockItemContext)
            this.scopeStack.pop()
            this.currentBlock = this.scopeStack.pop()
        }
    }


    override fun visitLabeledStatement(ctx: CParser.LabeledStatementContext): Any? {
        if (ctx.Identifier() != null) {
            val label = ctx.Identifier().text
            val block = LabeledBlock(label, this)
            this.scopeStack.peek().addBlock(block)

            val varTable = labeledBlockInputVarTable[label] ?: this.currentBlock.varTable
            block.varTable.putAll(varTable)
            this.currentBlock = block
            this.labeledBlocks[label] = block
        }

        return super.visitLabeledStatement(ctx)
    }


    private fun connectToPeekBlock(block: Block) {
        this.scopeStack.peek().addBlock(block)
    }

    fun optimizeBlocks() {
        this.rootBlock.doBlockRemove()
        this.rootBlock.optimizeGoto()
    }

    fun print() {
        println(this.rootBlock.toCode())
    }
}