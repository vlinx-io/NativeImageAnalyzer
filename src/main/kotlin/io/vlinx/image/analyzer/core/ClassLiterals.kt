package io.vlinx.image.analyzer.core

/** A DynamicHub names the represented Class, including array descriptors.
 * Plain binary names are not descriptors (a class named L or I is legal). */
internal object ClassLiterals {
    private val primitives = mapOf('Z' to "boolean", 'B' to "byte", 'C' to "char", 'S' to "short",
        'I' to "int", 'J' to "long", 'F' to "float", 'D' to "double")

    fun expression(hubName: String, sourceName: (String) -> String?): String? {
        val dimensions = hubName.takeWhile { it == '[' }.length
        val rest = hubName.drop(dimensions)
        val type = if (dimensions == 0) {
            if (rest in primitives.values || rest == "void") rest else sourceName(rest)
        } else if (rest.length == 1) primitives[rest.single()]
        else if (rest.startsWith('L') && rest.endsWith(';')) sourceName(rest.substring(1, rest.length - 1).replace('/', '.'))
        else null
        return type?.let { it + "[]".repeat(dimensions) + ".class" }
    }
}
