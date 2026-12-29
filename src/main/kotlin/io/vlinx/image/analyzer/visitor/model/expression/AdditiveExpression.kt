package io.vlinx.image.analyzer.visitor.model.expression


/**
 * @author:  vlinx (vlinx@vlinx.io)
 * @date:    2024/4/5
 */

class AdditiveExpression(expressions: List<Expression>, operators: List<String>) :
    OperationExpression(expressions, operators)