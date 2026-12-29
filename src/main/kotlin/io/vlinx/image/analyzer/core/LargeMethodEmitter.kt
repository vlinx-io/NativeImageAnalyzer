package io.vlinx.image.analyzer.core

/** Bound Java method size after native inlining/unrolling enlarged the original method. */
internal object LargeMethodEmitter {
    private const val GROUP_SIZE = 8

    fun emit(entry: Long, nodes: List<Long>, emitter: Structurer.Emitter,
             fields: Map<String, String>, returnType: String, receiver: Boolean): String {
        val ids = nodes.withIndex().associate { it.value to it.index }
        require(ids.size == nodes.size && entry in ids)
        fun edge(from: Long, to: Long): List<JStmt> = emitter.edge(from, to) +
            JStmt.Return(ids.getValue(to).toString())
        fun exit(stmts: List<JStmt>): List<JStmt> = stmts.flatMap {
            when (it) {
                is JStmt.Return -> {
                    require((returnType == "void") == (it.value == null))
                    listOfNotNull(it.value?.let { value -> JStmt.Assign("nia\$result", value) }, JStmt.Return("-1"))
                }
                else -> listOf(it)
            }
        }
        return buildString {
            // A local class captures parameters. Only the receiver needs an
            // explicit alias, because 'this' inside helpers names the frame.
            if (receiver) append("final var nia\$receiver = this;\n")
            append("class nia\$Frame {\n")
            fields.forEach { (name, type) -> append("    $type $name;\n") }
            if (returnType != "void") append("    $returnType nia\$result;\n")
            for ((group, chunk) in nodes.chunked(GROUP_SIZE).withIndex()) {
                append("    int step$group(int pc) {\n        switch (pc) {\n")
                for (node in chunk) {
                    val body = emitter.body(node)
                    val tail = when (val term = emitter.terminator(node)) {
                        is Structurer.Term.Goto -> edge(node, term.target)
                        is Structurer.Term.Cond -> listOf(JStmt.If(term.cond,
                            edge(node, term.taken), edge(node, term.fallthrough)))
                        is Structurer.Term.Exit -> exit(term.stmts)
                    }
                    append("        case ${ids.getValue(node)}: {\n")
                    append(JavaPrinter.print(body + tail, 3))
                    append("        }\n")
                }
                append("        default: throw new AssertionError(pc);\n        }\n    }\n")
            }
            append("    $returnType run() {\n        int pc = ${ids.getValue(entry)};\n")
            append("        while (pc >= 0) {\n            switch (pc / $GROUP_SIZE) {\n")
            for (group in nodes.chunked(GROUP_SIZE).indices)
                append("            case $group: pc = step$group(pc); break;\n")
            append("            default: throw new AssertionError(pc);\n            }\n        }\n")
            if (returnType != "void") append("        return nia\$result;\n")
            append("    }\n}\n")
            if (returnType != "void") append("return ")
            append("new nia\$Frame().run();\n")
        }
    }
}
