package io.vlinx.image.analyzer.codegen

/** Bind captured call identities consistently, including pre-rendered IR2 loops.
 * Only explicit return captures are supplied; mutable register aliases are not. */
internal object JavaReturnReferences {
    fun bind(code: String, captures: Map<String, String>): String {
        if (captures.isEmpty()) return code
        val masked = JavaQuotedText.mask(code)
        return masked.restore(Regex("\\bret_\\d+\\b").replace(masked.text) { captures[it.value] ?: it.value })
    }
}
