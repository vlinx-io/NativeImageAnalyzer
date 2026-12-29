package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaDeclarationScopes
import org.junit.jupiter.api.Test
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class JavaDeclarationScopesTest {
    @Test fun nestedLoopValuesCompileAndRemainAvailableInLaterLoops() {
        val body = """
            public static double compute() {
                if (true) {
                    for (int i = 0; i < 2; i++) {
                        if (true) {
                            double balance = 7.5;
                        }
                    }
                }
                for (int j = 0; j < 3; j++) {
                    balance += 0.5;
                }
                return balance;
            }
        """.trimIndent()
        assertEquals(9.0, compileAndRun(body))
    }

    @Test fun nestedArrayReferenceKeepsItsTypeAndIdentity() {
        val body = """
            public static double compute() {
                if (true) {
                    if (true) {
                        double[] row = new double[]{2.5, 3.5};
                    }
                }
                return row[0] + row[1];
            }
        """.trimIndent()
        assertEquals(6.0, compileAndRun(body))
    }

    @Test fun localDeclarationsDoNotMove() {
        val code = "void f() {\n    if (true) {\n        int x = 3;\n        use(x);\n    }\n}"
        assertEquals(code, JavaDeclarationScopes.hoist(code))
    }

    @Test fun siblingElseArmDoesNotShareTheThenDeclarationScope() {
        val body = """
            public static double compute() {
                if (false) {
                    double result = 3.0;
                } else {
                    result = 7.0;
                }
                return result;
            }
        """.trimIndent()
        assertEquals(7.0, compileAndRun(body, splitSiblingScopes = true))
    }

    @Test fun earlierLoopWritesRetainTheLaterInitializationPoint() {
        val body = """
            public static double compute() {
                if (true) {
                    result = 3.0;
                }
                double observed = result;
                if (true) {
                    double result = 7.0;
                }
                return observed + result;
            }
        """.trimIndent()
        assertEquals(10.0, compileAndRun(JavaDeclarationScopes.hoistEarlierUses(body), true))
    }

    @Test fun elseDeclarationMovesBeforeTheConditionalWithTerminatingThenArms() {
        val body = """
            public static double compute() {
                if (false) {
                    if (true) {
                        return 3.0;
                    } else {
                        return 4.0;
                    }
                } else {
                    double result = 7.0;
                }
                return result;
            }
        """.trimIndent()
        assertEquals(7.0, compileAndRun(body, true))
    }

    private fun compileAndRun(body: String, splitSiblingScopes: Boolean = false): Double {
        val dir = Files.createTempDirectory("nia-declaration-scope-test")
        try {
            val file = dir.resolve("ScopeFixture.java")
            Files.writeString(file, "public class ScopeFixture {\n" + JavaDeclarationScopes.hoist(body, splitSiblingScopes) + "\n}")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, file.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL())).use { loader ->
                return loader.loadClass("ScopeFixture").getMethod("compute").invoke(null) as Double
            }
        } finally {
            dir.toFile().deleteRecursively()
        }
    }
}
