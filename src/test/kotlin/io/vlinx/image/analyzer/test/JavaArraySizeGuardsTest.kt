package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaArraySizeGuards
import org.junit.jupiter.api.Test
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class JavaArraySizeGuardsTest {
    private val method = """
        public static int[] create(int n) {
            int[] a = new int[n];
            if (n>=0) {
                if (n>0) {
                    a[0] = 7;
                } else {
                    String braces = "} else {";
                }
            }
            return a;
        }
    """.trimIndent()

    @Test fun nestedElseKeepsTheReturnAndDeclarationInsideTheMethod() {
        val code = JavaArraySizeGuards.unwrap(method)
        assertTrue("if (n>=0)" !in code)
        val dir = Files.createTempDirectory("nia-array-guard-test")
        try {
            val file = dir.resolve("GuardFixture.java")
            Files.writeString(file, "public class GuardFixture {\n$code\n}")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, file.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL())).use { loader ->
                val create = loader.loadClass("GuardFixture").getMethod("create", Int::class.javaPrimitiveType)
                assertContentEquals(intArrayOf(), create.invoke(null, 0) as IntArray)
                assertContentEquals(intArrayOf(7), create.invoke(null, 1) as IntArray)
                assertContentEquals(intArrayOf(7, 0), create.invoke(null, 2) as IntArray)
                val failure = assertFailsWith<InvocationTargetException> { create.invoke(null, -1) }
                assertTrue(failure.cause is NegativeArraySizeException)
            }
        } finally { dir.toFile().deleteRecursively() }
    }

    @Test fun anUnrelatedOrChangedLengthDoesNotProveTheGuard() {
        val cases = listOf(
            method.replace("new int[n]", "new int[1]"),
            method.replace("if (n>=0)", "n = -1;\n    if (n>=0)"),
            method.replace("if (n>=0)", "n <<= 31;\n    if (n>=0)"),
            method.replace("if (n>=0)", "--n;\n    if (n>=0)"),
            method.replace("create(int n)", "create()"),
            method.replace("int[] a = new int[n];", "if (n>0) {\n        int[] a = new int[n];\n    }")
        )
        cases.forEach { assertEquals(it, JavaArraySizeGuards.unwrap(it)) }
    }
}
