package io.vlinx.image.analyzer.core

/**
 * Unified recognition and Java-identifier sanitization for GraalVM/JDK hidden lambda classes.
 *
 * GraalVM 21.0.2 named synthetic lambda classes `Host$$Lambda$<hex>`, whereas newer JDK 21 /
 * GraalVM 21.0.x builds (e.g. 21.0.12+) follow hidden-class naming `Host$$Lambda/0x<hex>`.
 * Binary lookups (`Hubs`, `SVMMethodMapping`, `ProgramFacts`) always keep the exact binary name,
 * while emitted Java source code and `.java` file paths sanitize `$$Lambda/` -> `$$Lambda$`
 * so identifiers and filesystem paths remain legal Java.
 */
object LambdaNames {
    private const val MARKER_DOLLAR = "\$\$Lambda\$"
    private const val MARKER_SLASH = "\$\$Lambda/"

    fun isLambda(className: String): Boolean =
        MARKER_DOLLAR in className || MARKER_SLASH in className

    fun hostOf(className: String): String {
        val d = className.indexOf(MARKER_DOLLAR)
        if (d >= 0) return className.substring(0, d)
        val s = className.indexOf(MARKER_SLASH)
        if (s >= 0) return className.substring(0, s)
        return className
    }

    fun isLambdaOf(className: String, owner: String): Boolean =
        className.startsWith("$owner$MARKER_DOLLAR") || className.startsWith("$owner$MARKER_SLASH")

    fun hasOwnerSuffixLambda(className: String, ownerSuffix: String): Boolean =
        "$ownerSuffix$MARKER_DOLLAR" in className || "$ownerSuffix$MARKER_SLASH" in className

    fun hostBeforeSuffixLambda(className: String, ownerSuffix: String): String {
        val d = className.indexOf("$ownerSuffix$MARKER_DOLLAR")
        if (d >= 0) return className.substring(0, d)
        val s = className.indexOf("$ownerSuffix$MARKER_SLASH")
        if (s >= 0) return className.substring(0, s)
        return className
    }

    /**
     * Converts a binary class name into a legal Java class/type identifier for source emission
     * and `.java` path mapping (`Host$$Lambda/0x...` -> `Host$$Lambda$0x...`).
     */
    fun toJavaIdentifier(className: String): String =
        if (MARKER_SLASH in className) className.replace(MARKER_SLASH, MARKER_DOLLAR) else className
}
