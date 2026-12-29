package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/6
 */

class LogicalOrExpression(expressions: List<Expression>, operators: List<String>) :
    OperationExpression(expressions, operators)