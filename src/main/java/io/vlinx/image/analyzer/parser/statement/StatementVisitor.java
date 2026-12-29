// Generated from Statement.g4 by ANTLR 4.13.1
package io.vlinx.image.analyzer.parser.statement;
import org.antlr.v4.runtime.tree.ParseTreeVisitor;

/**
 * This interface defines a complete generic visitor for a parse tree produced
 * by {@link StatementParser}.
 *
 * @param <T> The return type of the visit operation. Use {@link Void} for
 * operations with no return type.
 */
public interface StatementVisitor<T> extends ParseTreeVisitor<T> {
	/**
	 * Visit a parse tree produced by {@link StatementParser#number}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitNumber(StatementParser.NumberContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#className}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitClassName(StatementParser.ClassNameContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#instance}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitInstance(StatementParser.InstanceContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#addr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitAddr(StatementParser.AddrContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#descriptorClassName}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitDescriptorClassName(StatementParser.DescriptorClassNameContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#descriptorArray}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitDescriptorArray(StatementParser.DescriptorArrayContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#classInstance}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitClassInstance(StatementParser.ClassInstanceContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#operand}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitOperand(StatementParser.OperandContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#stmts}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitStmts(StatementParser.StmtsContext ctx);
	/**
	 * Visit a parse tree produced by the {@code AssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitAssignStmt(StatementParser.AssignStmtContext ctx);
	/**
	 * Visit a parse tree produced by the {@code RetAssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitRetAssignStmt(StatementParser.RetAssignStmtContext ctx);
	/**
	 * Visit a parse tree produced by the {@code IfStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitIfStmt(StatementParser.IfStmtContext ctx);
	/**
	 * Visit a parse tree produced by the {@code WhileStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitWhileStmt(StatementParser.WhileStmtContext ctx);
	/**
	 * Visit a parse tree produced by the {@code InvokeStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitInvokeStmt(StatementParser.InvokeStmtContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Expressionx}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitExpressionx(StatementParser.ExpressionxContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Else}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitElse(StatementParser.ElseContext ctx);
	/**
	 * Visit a parse tree produced by the {@code LBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitLBRACKET(StatementParser.LBRACKETContext ctx);
	/**
	 * Visit a parse tree produced by the {@code RBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitRBRACKET(StatementParser.RBRACKETContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Shift}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitShift(StatementParser.ShiftContext ctx);
	/**
	 * Visit a parse tree produced by the {@code TheVariable}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitTheVariable(StatementParser.TheVariableContext ctx);
	/**
	 * Visit a parse tree produced by the {@code AddOrSub}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitAddOrSub(StatementParser.AddOrSubContext ctx);
	/**
	 * Visit a parse tree produced by the {@code LogicNot}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitLogicNot(StatementParser.LogicNotContext ctx);
	/**
	 * Visit a parse tree produced by the {@code TheOperand}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitTheOperand(StatementParser.TheOperandContext ctx);
	/**
	 * Visit a parse tree produced by the {@code LogicAndOrOr}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitLogicAndOrOr(StatementParser.LogicAndOrOrContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Xor}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitXor(StatementParser.XorContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Equality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitEquality(StatementParser.EqualityContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Parentheses}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitParentheses(StatementParser.ParenthesesContext ctx);
	/**
	 * Visit a parse tree produced by the {@code MultiOrDiv}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitMultiOrDiv(StatementParser.MultiOrDivContext ctx);
	/**
	 * Visit a parse tree produced by the {@code Inequality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitInequality(StatementParser.InequalityContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#variable}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitVariable(StatementParser.VariableContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#invoke}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitInvoke(StatementParser.InvokeContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#arguments}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitArguments(StatementParser.ArgumentsContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#assign}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitAssign(StatementParser.AssignContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#retAssign}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitRetAssign(StatementParser.RetAssignContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#value}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitValue(StatementParser.ValueContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#if}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitIf(StatementParser.IfContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#while}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitWhile(StatementParser.WhileContext ctx);
	/**
	 * Visit a parse tree produced by {@link StatementParser#condition}.
	 * @param ctx the parse tree
	 * @return the visitor result
	 */
	T visitCondition(StatementParser.ConditionContext ctx);
}