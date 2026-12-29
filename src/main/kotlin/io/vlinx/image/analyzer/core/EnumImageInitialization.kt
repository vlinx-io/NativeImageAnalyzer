package io.vlinx.image.analyzer.core

/** Publish every enum identity before following references in the image object graph. */
internal object EnumImageInitialization {
    data class Constant(val name: String, val fields: Map<String, String>, val ownFields: Map<String, String> = emptyMap())
    private const val INITIALIZE = "nia\$initImageFields"

    fun ownInitializer(fields: Map<String, String>): String? = fields.takeIf { it.isNotEmpty() }?.let {
        "void $INITIALIZE() { " + it.entries.joinToString(" ") { (name, value) -> "this.$name = $value;" } + " }"
    }

    fun members(constants: List<Constant>): List<String> = buildList {
        val own = constants.any { it.ownFields.isNotEmpty() }
        if (own) add("void $INITIALIZE() {}")
        if (own || constants.any { it.fields.isNotEmpty() }) add(buildString {
            append("static {\n")
            for (constant in constants) {
                for ((field, value) in constant.fields)
                    append("    ${constant.name}.$field = $value;\n")
                if (constant.ownFields.isNotEmpty()) append("    ${constant.name}.$INITIALIZE();\n")
            }
            append("}")
        })
    }
}
