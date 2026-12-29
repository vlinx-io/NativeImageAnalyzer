package io.vlinx.image.analyzer.codegen

internal object JavaDeclarations {
    private val declaration = Regex("""^\s*(?:final\s+)?([A-Za-z_$][\w.$]*(?:<[^>]*>)?(?:\[\])*)\s+([A-Za-z_$][\w$]*)\s*=[^=]""")
    private val keywords = setOf("return", "throw", "new", "else", "case", "yield", "if", "while", "for", "do")
    fun initializedName(line: String): String? = declaration.find(line)?.takeIf { it.groupValues[1] !in keywords }?.groupValues?.get(2)
}
