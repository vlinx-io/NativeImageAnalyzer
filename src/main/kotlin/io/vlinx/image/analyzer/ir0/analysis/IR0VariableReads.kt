package io.vlinx.image.analyzer.ir0.analysis

import io.vlinx.image.analyzer.ir0.analysis.data.Expression
import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation
import io.vlinx.image.analyzer.ir0.insn.AssignInsn
import io.vlinx.image.analyzer.ir0.insn.IR0Insn
import io.vlinx.image.analyzer.ir0.visitor.AssignVisitor
import io.vlinx.image.analyzer.parser.statement.StatementLexer
import io.vlinx.image.analyzer.parser.statement.StatementParser
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream

/** Read operands before rendering typed operations as Java casts. The legacy
 * statement grammar stops at `(int)` and otherwise silently loses these reads. */
object IR0VariableReads {
    fun analyze(insn: IR0Insn): AssignVisitor {
        val visitor = analyze(insn.brief())
        // Expressions form a DAG. Read sets are idempotent, so shared subgraphs
        // need one traversal, and identical leaf texts need one parser pass.
        val operandSeen = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Any, Boolean>())
        val typedSeen = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Any, Boolean>())
        val leafTexts = HashSet<String>()
        fun operands(value: Any?) {
            if (value == null || !operandSeen.add(value)) return
            when (value) {
                is NativeScalarOperation -> value.arguments.forEach(::operands)
                is Expression -> value.items.forEach(::operands)
                else -> {
                    val text = value.toString()
                    if (leafTexts.add(text)) {
                        visitor.values.addAll(analyze(text).values)
                        // 单独一个叶子(寄存器名)不成句，套一个赋值让语法把它当右值解析
                        visitor.values.addAll(analyze("rax = $text").values)
                    }
                }
            }
        }
        fun typed(value: Any?) {
            if (value == null || !typedSeen.add(value)) return
            when (value) {
                is NativeScalarOperation -> operands(value)
                is Expression -> value.items.forEach(::typed)
            }
        }
        if (insn is AssignInsn) {
            typed(insn.value)
            // 语法不认栈槽做左值(sp_36 = rsi 整句解析失败)，右边的读取会全丢
            if (visitor.assign.isEmpty()) operands(insn.value)
        }
        // 调用实参里的类型化运算：文本语法遇到 (int) 就停，读取同样会丢
        if (insn is io.vlinx.image.analyzer.ir0.insn.CallInsn) insn.paramMap.values.forEach(::operands)
        return visitor
    }

    fun analyze(stmt: String): AssignVisitor {
        val lexer = StatementLexer(CharStreams.fromString(stmt))
        lexer.removeErrorListeners()
        val parser = StatementParser(CommonTokenStream(lexer))
        parser.removeErrorListeners()
        return AssignVisitor().also { it.visit(parser.stmt()) }
    }
}
