package io.vlinx.image.analyzer.visitor

import io.vlinx.image.analyzer.parser.c.CBaseVisitor
import io.vlinx.image.analyzer.parser.c.CParser
import io.vlinx.image.analyzer.parser.c.CParser.AssignmentExpressionContext
import io.vlinx.image.analyzer.pseudo.Block
import org.antlr.v4.runtime.tree.ParseTree
import org.antlr.v4.runtime.tree.TerminalNodeImpl


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/3/31
 */

class VlxCVisitor : CBaseVisitor<Any?>() {


    override fun visitStatement(ctx: CParser.StatementContext): Any? {
        if (ctx.expressionStatement() != null) {
            val result = visitExpressionStatement(ctx.expressionStatement())
        } else if (ctx.selectionStatement() != null) {
            visitSelectionStatement(ctx.selectionStatement())
        }


        return super.visitStatement(ctx)
    }

    override fun visitSelectionStatement(ctx: CParser.SelectionStatementContext): Any? {
        if (ctx.If() != null) {
            val thenStmt = ctx.statement()[0]

            if (ctx.Else() != null) {
                val elseStmt = ctx.statement()[1]
            }
        } else {

        }

        return super.visitSelectionStatement(ctx)
    }

    override fun visitExpressionStatement(ctx: CParser.ExpressionStatementContext): Any? {
        if (ctx.expression() != null) {
            return visitExpression(ctx.expression())
        }

        return null
    }

    override fun visitExpression(ctx: CParser.ExpressionContext): Any? {
        val assignList = mutableListOf<AssignmentExpressionContext>()

        for (assignExpr in ctx.assignmentExpression()) {
            val result = visitAssignmentExpression(assignExpr) ?: continue
            assignList.add(result as AssignmentExpressionContext)
        }

        return assignList
    }

    override fun visitAssignmentExpression(ctx: AssignmentExpressionContext): Any? {

        // 赋值语句
        if (ctx.unaryExpression() != null) {
            if (findStackRegister(ctx)) {
                // 包含rsp的赋值都忽略
                return null
            }
            if (findTlabRegister(ctx)) {
                // 包含r15的赋值都忽略
                return null
            }
        }

        return ctx
    }

    private fun findStackRegister(tree: ParseTree): Boolean {

        for (i in 0 until tree.childCount) {
            val child = tree.getChild(i)

            if (child is TerminalNodeImpl && child.text == "rsp") {
                return true
            }

            for (i in 0 until child.childCount) {
                val item = child.getChild(i)
                val result = findStackRegister(item)
                if (result) return true
            }
        }

        return false
    }

    private fun findTlabRegister(tree: ParseTree): Boolean {
        for (i in 0 until tree.childCount) {
            val child = tree.getChild(i)

            if (child is TerminalNodeImpl && child.text == "r15") {
                return true
            }

            for (j in 0 until child.childCount) {
                val item = child.getChild(j)
                val result = findTlabRegister(item)
                if (result) return true
            }

        }

        return false
    }

}