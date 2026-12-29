package io.vlinx.image.analyzer.codegen

/** The failed nonzero guard enters the VM's implicit integer-division trap. */
internal object ImplicitDivisionExit {
    fun statement(condition: String, target: String): String? {
        if (target.substringBefore('(') !in setOf(
                "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArithmeticException",
                "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewDivisionByZeroException")) return null
        if (!Regex("""(?:while|if)\s*\(\s*(?:\w+\s*!=\s*0|0\s*!=\s*\w+)\s*\)""").matches(condition)) return null
        return "throw new ArithmeticException(\"/ by zero\");"
    }
}
