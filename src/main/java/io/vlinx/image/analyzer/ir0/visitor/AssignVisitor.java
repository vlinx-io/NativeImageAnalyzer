package io.vlinx.image.analyzer.ir0.visitor;

import io.vlinx.image.analyzer.parser.statement.StatementBaseVisitor;
import io.vlinx.image.analyzer.parser.statement.StatementParser;

import java.util.HashSet;
import java.util.Set;

public class AssignVisitor extends StatementBaseVisitor {

    private String assign = "";
    private Set<String> values = new HashSet<>();

    @Override
    public Object visitVariable(StatementParser.VariableContext ctx) {
        if (ctx.parent instanceof StatementParser.AssignContext) {
            // on the left
            this.assign = ctx.getText();
        } else {
            // on the right
            this.values.add(ctx.getText());
        }

        return super.visitVariable(ctx);
    }

    public String getAssign() {
        return assign;
    }

    public Set<String> getValues() {
        return values;
    }



}
