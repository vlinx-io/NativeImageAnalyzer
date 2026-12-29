package io.vlinx.image.analyzer.core

/** Canonical image objects: allocate every identity before assigning any fields. */
internal object HeapObjectGraph {
    data class Node(val type: String, val fields: Map<Long, String>)
    fun name(offset: Long) = "o_${offset.toString(16)}"

    fun declaration(
        nodes: Map<Long, Node>,
        fieldNameFor: (String, Long) -> String = { _, field -> ProgramFacts.fieldName(field) }
    ): String = buildString {
        append("public static final class nia\$ObjectHeap {\n")
        for ((offset, node) in nodes) {
            val emittedType = LambdaNames.toJavaIdentifier(node.type)
            append("    public static final $emittedType ${name(offset)} = new $emittedType();\n")
        }
        append("    static {\n")
        for ((offset, node) in nodes) for ((field, value) in node.fields)
            append("        ${name(offset)}.${fieldNameFor(node.type, field)} = $value;\n")
        append("    }\n}")
    }
}
