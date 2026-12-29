// Generated from Statement.g4 by ANTLR 4.13.1
package io.vlinx.image.analyzer.parser.statement;
import org.antlr.v4.runtime.tree.ParseTreeListener;

/**
 * This interface defines a complete listener for a parse tree produced by
 * {@link StatementParser}.
 */
public interface StatementListener extends ParseTreeListener {
	/**
	 * Enter a parse tree produced by {@link StatementParser#number}.
	 * @param ctx the parse tree
	 */
	void enterNumber(StatementParser.NumberContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#number}.
	 * @param ctx the parse tree
	 */
	void exitNumber(StatementParser.NumberContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#className}.
	 * @param ctx the parse tree
	 */
	void enterClassName(StatementParser.ClassNameContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#className}.
	 * @param ctx the parse tree
	 */
	void exitClassName(StatementParser.ClassNameContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#instance}.
	 * @param ctx the parse tree
	 */
	void enterInstance(StatementParser.InstanceContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#instance}.
	 * @param ctx the parse tree
	 */
	void exitInstance(StatementParser.InstanceContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#addr}.
	 * @param ctx the parse tree
	 */
	void enterAddr(StatementParser.AddrContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#addr}.
	 * @param ctx the parse tree
	 */
	void exitAddr(StatementParser.AddrContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#descriptorClassName}.
	 * @param ctx the parse tree
	 */
	void enterDescriptorClassName(StatementParser.DescriptorClassNameContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#descriptorClassName}.
	 * @param ctx the parse tree
	 */
	void exitDescriptorClassName(StatementParser.DescriptorClassNameContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#descriptorArray}.
	 * @param ctx the parse tree
	 */
	void enterDescriptorArray(StatementParser.DescriptorArrayContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#descriptorArray}.
	 * @param ctx the parse tree
	 */
	void exitDescriptorArray(StatementParser.DescriptorArrayContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#classInstance}.
	 * @param ctx the parse tree
	 */
	void enterClassInstance(StatementParser.ClassInstanceContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#classInstance}.
	 * @param ctx the parse tree
	 */
	void exitClassInstance(StatementParser.ClassInstanceContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#operand}.
	 * @param ctx the parse tree
	 */
	void enterOperand(StatementParser.OperandContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#operand}.
	 * @param ctx the parse tree
	 */
	void exitOperand(StatementParser.OperandContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#stmts}.
	 * @param ctx the parse tree
	 */
	void enterStmts(StatementParser.StmtsContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#stmts}.
	 * @param ctx the parse tree
	 */
	void exitStmts(StatementParser.StmtsContext ctx);
	/**
	 * Enter a parse tree produced by the {@code AssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterAssignStmt(StatementParser.AssignStmtContext ctx);
	/**
	 * Exit a parse tree produced by the {@code AssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitAssignStmt(StatementParser.AssignStmtContext ctx);
	/**
	 * Enter a parse tree produced by the {@code RetAssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterRetAssignStmt(StatementParser.RetAssignStmtContext ctx);
	/**
	 * Exit a parse tree produced by the {@code RetAssignStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitRetAssignStmt(StatementParser.RetAssignStmtContext ctx);
	/**
	 * Enter a parse tree produced by the {@code IfStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterIfStmt(StatementParser.IfStmtContext ctx);
	/**
	 * Exit a parse tree produced by the {@code IfStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitIfStmt(StatementParser.IfStmtContext ctx);
	/**
	 * Enter a parse tree produced by the {@code WhileStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterWhileStmt(StatementParser.WhileStmtContext ctx);
	/**
	 * Exit a parse tree produced by the {@code WhileStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitWhileStmt(StatementParser.WhileStmtContext ctx);
	/**
	 * Enter a parse tree produced by the {@code InvokeStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterInvokeStmt(StatementParser.InvokeStmtContext ctx);
	/**
	 * Exit a parse tree produced by the {@code InvokeStmt}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitInvokeStmt(StatementParser.InvokeStmtContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Expressionx}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterExpressionx(StatementParser.ExpressionxContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Expressionx}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitExpressionx(StatementParser.ExpressionxContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Else}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterElse(StatementParser.ElseContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Else}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitElse(StatementParser.ElseContext ctx);
	/**
	 * Enter a parse tree produced by the {@code LBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterLBRACKET(StatementParser.LBRACKETContext ctx);
	/**
	 * Exit a parse tree produced by the {@code LBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitLBRACKET(StatementParser.LBRACKETContext ctx);
	/**
	 * Enter a parse tree produced by the {@code RBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void enterRBRACKET(StatementParser.RBRACKETContext ctx);
	/**
	 * Exit a parse tree produced by the {@code RBRACKET}
	 * labeled alternative in {@link StatementParser#stmt}.
	 * @param ctx the parse tree
	 */
	void exitRBRACKET(StatementParser.RBRACKETContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Shift}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterShift(StatementParser.ShiftContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Shift}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitShift(StatementParser.ShiftContext ctx);
	/**
	 * Enter a parse tree produced by the {@code TheVariable}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterTheVariable(StatementParser.TheVariableContext ctx);
	/**
	 * Exit a parse tree produced by the {@code TheVariable}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitTheVariable(StatementParser.TheVariableContext ctx);
	/**
	 * Enter a parse tree produced by the {@code AddOrSub}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterAddOrSub(StatementParser.AddOrSubContext ctx);
	/**
	 * Exit a parse tree produced by the {@code AddOrSub}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitAddOrSub(StatementParser.AddOrSubContext ctx);
	/**
	 * Enter a parse tree produced by the {@code LogicNot}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterLogicNot(StatementParser.LogicNotContext ctx);
	/**
	 * Exit a parse tree produced by the {@code LogicNot}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitLogicNot(StatementParser.LogicNotContext ctx);
	/**
	 * Enter a parse tree produced by the {@code TheOperand}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterTheOperand(StatementParser.TheOperandContext ctx);
	/**
	 * Exit a parse tree produced by the {@code TheOperand}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitTheOperand(StatementParser.TheOperandContext ctx);
	/**
	 * Enter a parse tree produced by the {@code LogicAndOrOr}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterLogicAndOrOr(StatementParser.LogicAndOrOrContext ctx);
	/**
	 * Exit a parse tree produced by the {@code LogicAndOrOr}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitLogicAndOrOr(StatementParser.LogicAndOrOrContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Xor}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterXor(StatementParser.XorContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Xor}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitXor(StatementParser.XorContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Equality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterEquality(StatementParser.EqualityContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Equality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitEquality(StatementParser.EqualityContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Parentheses}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterParentheses(StatementParser.ParenthesesContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Parentheses}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitParentheses(StatementParser.ParenthesesContext ctx);
	/**
	 * Enter a parse tree produced by the {@code MultiOrDiv}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterMultiOrDiv(StatementParser.MultiOrDivContext ctx);
	/**
	 * Exit a parse tree produced by the {@code MultiOrDiv}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitMultiOrDiv(StatementParser.MultiOrDivContext ctx);
	/**
	 * Enter a parse tree produced by the {@code Inequality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void enterInequality(StatementParser.InequalityContext ctx);
	/**
	 * Exit a parse tree produced by the {@code Inequality}
	 * labeled alternative in {@link StatementParser#expr}.
	 * @param ctx the parse tree
	 */
	void exitInequality(StatementParser.InequalityContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#variable}.
	 * @param ctx the parse tree
	 */
	void enterVariable(StatementParser.VariableContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#variable}.
	 * @param ctx the parse tree
	 */
	void exitVariable(StatementParser.VariableContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#invoke}.
	 * @param ctx the parse tree
	 */
	void enterInvoke(StatementParser.InvokeContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#invoke}.
	 * @param ctx the parse tree
	 */
	void exitInvoke(StatementParser.InvokeContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#arguments}.
	 * @param ctx the parse tree
	 */
	void enterArguments(StatementParser.ArgumentsContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#arguments}.
	 * @param ctx the parse tree
	 */
	void exitArguments(StatementParser.ArgumentsContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#assign}.
	 * @param ctx the parse tree
	 */
	void enterAssign(StatementParser.AssignContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#assign}.
	 * @param ctx the parse tree
	 */
	void exitAssign(StatementParser.AssignContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#retAssign}.
	 * @param ctx the parse tree
	 */
	void enterRetAssign(StatementParser.RetAssignContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#retAssign}.
	 * @param ctx the parse tree
	 */
	void exitRetAssign(StatementParser.RetAssignContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#value}.
	 * @param ctx the parse tree
	 */
	void enterValue(StatementParser.ValueContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#value}.
	 * @param ctx the parse tree
	 */
	void exitValue(StatementParser.ValueContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#if}.
	 * @param ctx the parse tree
	 */
	void enterIf(StatementParser.IfContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#if}.
	 * @param ctx the parse tree
	 */
	void exitIf(StatementParser.IfContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#while}.
	 * @param ctx the parse tree
	 */
	void enterWhile(StatementParser.WhileContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#while}.
	 * @param ctx the parse tree
	 */
	void exitWhile(StatementParser.WhileContext ctx);
	/**
	 * Enter a parse tree produced by {@link StatementParser#condition}.
	 * @param ctx the parse tree
	 */
	void enterCondition(StatementParser.ConditionContext ctx);
	/**
	 * Exit a parse tree produced by {@link StatementParser#condition}.
	 * @param ctx the parse tree
	 */
	void exitCondition(StatementParser.ConditionContext ctx);
}