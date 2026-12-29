package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaVoidReturns
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class JavaVoidReturnsTest {
    @Test fun returnInsideWhileMustExitInsteadOfTakingBackEdge() {
        val code = """
            void f() {
                while (i != 0) {
                    if (i > k) {
                        print(i);
                        return;
                    } else {
                        i++;
                    }
                }
            }
        """.trimIndent()
        assertEquals(code, JavaVoidReturns.remove(code))
    }

    @Test fun returnInsideForOrDoRemainsEvenAtEndOfMethod() {
        for (header in listOf("for (int i=0; i<3; i++)", "do", "while (true)")) {
            val code = "void f() {\n    $header {\n        return;\n    }\n}"
            assertEquals(code, JavaVoidReturns.remove(code))
        }
    }

    @Test fun bracesAndLoopWordsInsideStringsAreNotScopes() {
        val code = "void f() {\n    print(\"while { \\\" }\"); // for {\n    return;\n}"
        assertEquals(code.replace("    return;\n", ""), JavaVoidReturns.remove(code))
    }

    @Test fun terminalReturnOutsideLoopCanBeRemoved() {
        assertEquals("void f() {\n    print();\n}", JavaVoidReturns.remove("void f() {\n    print();\n    return;\n}"))
    }

    @Test fun siblingLoopDoesNotPreventRemovingTerminalReturn() {
        val code = "void f() {\n    if (test) {\n        return;\n    } else {\n        while (test) {\n            return;\n        }\n    }\n}"
        val result = JavaVoidReturns.remove(code)
        assertEquals(1, Regex("return;").findAll(result).count())
        assertTrue(result.contains("while (test) {\n            return;"))
    }
}
