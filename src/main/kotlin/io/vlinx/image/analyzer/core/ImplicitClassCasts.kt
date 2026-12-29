package io.vlinx.image.analyzer.core

/** The object-returning SVM cast-failure foreign call. Unlike a Java checkcast,
 * it creates the exception with the image runtime's message and leaves throwing
 * it to the caller. Both arguments must be evaluated exactly once. */
internal object ImplicitClassCasts {
    /** A later field access may emit a Java cast, but observable writes or calls
     * can precede that access. Keep the native check at its original position.
     * Cached variants are preserved too, even though their identity contract is
     * not yet lowered; an explicit fallback is safer than delaying the throw. */
    fun mustPreserve(name: String): Boolean = name in setOf(
        "com.oracle.svm.core.snippets.ImplicitExceptions.createClassCastException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastExceptionWithArgs",
        "com.oracle.svm.core.snippets.ImplicitExceptions.getCachedClassCastException",
        "com.oracle.svm.core.snippets.ImplicitExceptions.throwCachedClassCastException")

    /** These are three distinct SVM foreign-call contracts. Creating an object
     * must not throw it; the two throw entries must not fall through. */
    fun resolve(name: String, site: CallSite, abi: TargetAbi = TargetAbi.current()): CorePipeline.ResolvedCall? {
        val prefix = "com.oracle.svm.core.snippets.ImplicitExceptions."
        val kind = when (name) {
            prefix + "createClassCastException" -> "implicit-cast"
            prefix + "throwNewClassCastExceptionWithArgs" -> "throw-cast"
            prefix + "throwNewClassCastException" -> "throw"
            else -> return null
        }
        val params = if (kind == "throw") emptyList() else listOf("java.lang.Object", "java.lang.Object")
        val args = if (kind == "throw") emptyList() else listOf(
            site.env[abi.intArg(0)] ?: throw CorePipeline.Unsupported("cast source"),
            site.env[abi.intArg(1)] ?: throw CorePipeline.Unsupported("cast target"))
        return CorePipeline.ResolvedCall(CoreSignature("java.lang.ClassCastException",
            if (kind == "throw") "<init>" else "<implicit-cast>", params,
            "java.lang.ClassCastException", true, true), args, site, null, kind)
    }

    const val helper = "nia\$classCast"
    fun call(value: String, expected: String) = "$helper($value, $expected)"
    val declaration = """
        private static java.lang.ClassCastException $helper(java.lang.Object value, java.lang.Object expected) {
            java.lang.String target = expected instanceof java.lang.Class
                ? ((java.lang.Class<?>) expected).getTypeName() : java.lang.String.valueOf(expected);
            return new java.lang.ClassCastException(value.getClass().getTypeName() + " cannot be cast to " + target);
        }
    """.trimIndent()
}
