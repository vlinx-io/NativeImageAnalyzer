package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaOptionalInputs
import org.junit.jupiter.api.Test
import kotlin.test.*

class JavaOptionalInputsTest {
    @Test fun optionalParsingKeepsTheActualInvocation() {
        assertEquals("int answer = (args.length == 0 ? 0 : java.lang.Integer.parseInt(args[0], 16))",
            JavaOptionalInputs.defaultZero("int answer = java.lang.Integer.parseInt(args[0], 16)"))
        assertFails { JavaOptionalInputs.defaultZero("int answer = unrelated(args[0])") }
        assertFails { JavaOptionalInputs.defaultZero("java.lang.Integer.parseInt(args[0])") }
    }
    @Test fun nullableReadDoesNotRewriteQuotedOrCommentedText() {
        val source = """
            public static void main(String[] args) {
                // args[0]
                System.out.println("args[0]" + args[0].length());
            }
        """.trimIndent()
        val actual = JavaOptionalInputs.nullableString(source, 123)
        assertContains(actual, "String nativeOptionalString7b = args.length == 0 ? null : args[0];")
        assertContains(actual, "// args[0]")
        assertContains(actual, "\"args[0]\" + nativeOptionalString7b.length()")
    }
    @Test fun optionalPresenceWrapperKeepsExistingHandler() {
        val code = """
            public static void main(String[] args) {
                if (args.length != 0) {
                    try {
                        System.out.println(args[0].length());
                    } catch (NullPointerException e) {
                        System.out.println("} args[0]" + e.getMessage());
                    }
                }
            }
        """.trimIndent()
        val result = JavaOptionalInputs.nullableString(code, 123)
        assertFalse(result.contains("if (args.length"))
        assertContains(result, "catch (NullPointerException e)")
        assertContains(result, "nativeOptionalString7b.length()")
        assertContains(result, "\"} args[0]\"")
        assertFails { JavaOptionalInputs.nullableString(code.replace("}\n}", "} else {}\n}"), 123) }
    }
    @Test fun indexedDefaultKeepsHandlerAndFollowingOutput() {
        for (index in listOf(1, 4, 17)) {
            for (condition in listOf("args.length >= ${index + 1}", "args.length > $index")) {
                val source = """
                    public static void main(String[] args) {
                        if ($condition) {
                            try {
                                System.out.println(args[$index].length());
                            } catch (NullPointerException e) {
                                System.out.println("args[$index]" + e.getMessage());
                            }
                            System.out.println("finished");
                        }
                    }
                """.trimIndent()
                val result = JavaOptionalInputs.nullableString(source, 123, index)
                assertFalse(result.contains("if (args.length"))
                assertContains(result, "args.length <= $index ? null : args[$index]")
                assertContains(result, "nativeOptionalString7b.length()")
                assertContains(result, "System.out.println(\"args[$index]\" + e.getMessage())")
                assertContains(result, "System.out.println(\"finished\")")
            }
        }
    }

}
