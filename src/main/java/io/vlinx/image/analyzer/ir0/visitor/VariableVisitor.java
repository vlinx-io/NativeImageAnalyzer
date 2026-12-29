package io.vlinx.image.analyzer.ir0.visitor;

import io.vlinx.image.analyzer.parser.statement.StatementBaseVisitor;
import io.vlinx.image.analyzer.parser.statement.StatementParser;

import java.util.LinkedHashSet;
import java.util.Set;

public class VariableVisitor extends StatementBaseVisitor {

    public Set<String> variables = new LinkedHashSet<>();

    @Override
    public Object visitVariable(StatementParser.VariableContext ctx) {
        variables.add(ctx.getText());
        return super.visitVariable(ctx);
    }
}
