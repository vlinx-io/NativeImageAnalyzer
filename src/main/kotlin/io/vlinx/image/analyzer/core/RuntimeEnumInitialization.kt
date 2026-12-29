package io.vlinx.image.analyzer.core

/** A nameable JVM initialization barrier for a native enum's anonymous subclass. */
internal object RuntimeEnumInitialization {
    fun holder(name: String, parent: String, members: List<String>): String = buildString {
        append("static final class $name {\n")
        // JVM marks this holder as initializing before initializing the parent.
        // Reentrant requests, failed initialization and subsequent requests are
        // therefore handled by the JVM, including the parent-first requirement.
        append("    static { $parent.nia\$ensureInitialized(); }\n")
        append("    public static void nia\$ensureInitialized() {}\n")
        for (member in members) append(member.prependIndent("    ")).append('\n')
        append('}')
    }
}
