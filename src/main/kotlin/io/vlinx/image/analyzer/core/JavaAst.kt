package io.vlinx.image.analyzer.core

/** 新核心输出的 Java 语句树。表达式在这一层已经是渲染好的 Java 文本(由 L5 按类型生成)。 */
sealed interface JStmt {
    /** label: { body } —— break label 跳到块后 */
    data class Block(val label: String?, val body: List<JStmt>) : JStmt
    /** label: while (true) { body } —— continue label 回到循环头 */
    data class Loop(val label: String, val body: List<JStmt>) : JStmt
    data class If(val cond: String, val then: List<JStmt>, val otherwise: List<JStmt>) : JStmt
    data class Break(val label: String?) : JStmt
    data class Continue(val label: String?) : JStmt
    data class Return(val value: String?) : JStmt
    data class Throw(val value: String) : JStmt
    /** 单独成句的表达式(方法调用) */
    data class Eval(val expr: String) : JStmt
    data class Assign(val target: String, val value: String) : JStmt
    data class Declare(val type: String, val name: String, val init: String?) : JStmt
    data class Comment(val text: String) : JStmt
    /** try { body } catch (type name) { handler } */
    data class Try(val body: List<JStmt>, val type: String, val name: String, val handler: List<JStmt>) : JStmt
    data class Synchronized(val reference: String, val body: List<JStmt>) : JStmt
    /** Intermediate native operation; must be paired and contracted before printing. */
    data class Monitor(val enter: Boolean, val site: Long, val reference: String) : JStmt
}

object JavaPrinter {
    fun print(stmts: List<JStmt>, indent: Int = 2): String = buildString { emit(this, stmts, indent) }

    private fun emit(out: StringBuilder, stmts: List<JStmt>, level: Int) {
        val pad = "    ".repeat(level)
        for (s in stmts) when (s) {
            is JStmt.Block -> {
                if (s.label == null) { out.append(pad).append("{\n"); emit(out, s.body, level + 1); out.append(pad).append("}\n") }
                else { out.append(pad).append("${s.label}: {\n"); emit(out, s.body, level + 1); out.append(pad).append("}\n") }
            }
            is JStmt.Loop -> { out.append(pad).append("${s.label}: while (true) {\n"); emit(out, s.body, level + 1); out.append(pad).append("}\n") }
            is JStmt.If -> {
                out.append(pad).append("if (${s.cond}) {\n"); emit(out, s.then, level + 1)
                if (s.otherwise.isEmpty()) out.append(pad).append("}\n")
                else if (s.otherwise.size == 1 && s.otherwise[0] is JStmt.If) {
                    out.append(pad).append("} else "); val inner = StringBuilder(); emit(inner, s.otherwise, level)
                    out.append(inner.toString().trimStart())
                } else { out.append(pad).append("} else {\n"); emit(out, s.otherwise, level + 1); out.append(pad).append("}\n") }
            }
            is JStmt.Break -> out.append(pad).append(if (s.label == null) "break;\n" else "break ${s.label};\n")
            is JStmt.Continue -> out.append(pad).append(if (s.label == null) "continue;\n" else "continue ${s.label};\n")
            is JStmt.Return -> out.append(pad).append(if (s.value == null) "return;\n" else "return ${s.value};\n")
            is JStmt.Throw -> out.append(pad).append("throw ${s.value};\n")
            is JStmt.Eval -> out.append(pad).append("${s.expr};\n")
            is JStmt.Assign -> out.append(pad).append("${s.target} = ${s.value};\n")
            is JStmt.Declare -> out.append(pad).append(if (s.init == null) "${s.type} ${s.name};\n" else "${s.type} ${s.name} = ${s.init};\n")
            is JStmt.Comment -> out.append(pad).append("// ${s.text}\n")
            is JStmt.Try -> {
                out.append(pad).append("try {\n"); emit(out, s.body, level + 1)
                out.append(pad).append("} catch (${s.type} ${s.name}) {\n"); emit(out, s.handler, level + 1); out.append(pad).append("}\n")
            }
            is JStmt.Synchronized -> {
                out.append(pad).append("synchronized (${s.reference}) {\n")
                emit(out, s.body, level + 1); out.append(pad).append("}\n")
            }
            is JStmt.Monitor -> throw CorePipeline.Unsupported("unstructured monitor operation")
        }
    }
}
