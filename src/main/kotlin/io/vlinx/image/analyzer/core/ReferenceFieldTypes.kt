package io.vlinx.image.analyzer.core

/** Recover a reference storage type from independently established parameter uses. */
internal object ReferenceFieldTypes {
    /** Branch witnesses may widen an independent bound, never narrow it. */
    fun withPossibleValues(bound: String, possible: Set<String>, common: (List<String>) -> String?): String? {
        if (possible.isEmpty()) return bound
        if (bound in ProgramFacts.PRIMITIVE) return null
        return common(listOf(bound) + possible)
    }

    /** A decoded load proves reference storage even before a non-null write is typed. */
    fun referenceStorage(widths: Set<Int>, stores: Collection<String>, loads: Set<String>): Boolean =
        widths == setOf(4) && stores.none { it in ProgramFacts.PRIMITIVE } &&
            ("ref" in loads || stores.any { it !in setOf("const", "?", "null") })

    fun fromUses(width: Int, stores: List<String>, loads: Set<String>, uses: Set<String>): String? {
        if (width != 4 || stores.any { it != "ref?" && it != "const" }) return null
        // An unwritten field can retain Java's default null. Its compressed
        // decode proves reference storage; a known call parameter bounds its
        // type even when no non-null store survives compilation.
        if (stores.isEmpty() && "ref" !in loads) return null
        return uses.singleOrNull()?.takeUnless {
            it in ProgramFacts.PRIMITIVE || it in setOf("?", "ref?", "null", "const", "any", "void")
        }
    }
}
