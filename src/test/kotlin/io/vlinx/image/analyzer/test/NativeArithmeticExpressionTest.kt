package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir0.analysis.data.Expression
import org.junit.jupiter.api.Test
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class NativeArithmeticExpressionTest {
    private fun op(a: Any, operator: String, b: Any) = Expression(listOf(a, operator, b))

    @Test fun productAndQuotientKeepTheirOperands() {
        assertEquals("a*(b-c)/d", op(op("a", "*", op("b", "-", "c")), "/", "d").toString())
        assertEquals("a*(b+c*d)", op("a", "*", Expression(listOf("b", "+", "c", "*", "d"))).toString())
        assertEquals("a/(b*c)", op("a", "/", op("b", "*", "c")).toString())
        assertEquals("a-(b-c)", op("a", "-", op("b", "-", "c")).toString())
    }

    @Test fun wrappersAndShiftsKeepGrouping() {
        assertEquals("a*(b+1)", op("a", "*", Expression(listOf(op("b", "+", 1)))).toString())
        assertEquals("(a>>b)+c", op(op("a", ">>", "b"), "+", "c").toString())
        assertEquals("a+(b+c)", op("a", "+", op("b", "+", "c")).toString())
    }

    @Test fun generatedIntegerOperationsOverflowBeforeTruncatingDivision() {
        val expression = op(op("a", "*", op(op("n", "-", "i"), "+", 1)), "/", "i")
        val dir = Files.createTempDirectory("nia-native-arithmetic")
        try {
            val file = dir.resolve("ArithmeticFixture.java")
            Files.writeString(file, "public class ArithmeticFixture { public static int f(int a, int n, int i) { return $expression; } }")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, file.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL())).use { loader ->
                val method = loader.loadClass("ArithmeticFixture").getMethod("f", Int::class.javaPrimitiveType, Int::class.javaPrimitiveType, Int::class.javaPrimitiveType)
                for ((a, n, i) in listOf(Triple(13, 49, 6), Triple(-7, 5, 3), Triple(Int.MAX_VALUE, 3, 2), Triple(Int.MIN_VALUE, -1, -1), Triple(7654321, Int.MIN_VALUE, 7))) {
                    val expected = a * (n - i + 1) / i
                    assertEquals(expected, method.invoke(null, a, n, i))
                }
            }
        } finally { dir.toFile().deleteRecursively() }
    }
}
