package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeScalarArithmeticTest {
    @Test fun emittedAdditionKeepsJavaIntWraparound() {
        val directory = Files.createTempDirectory("native-scalar-test")
        try {
            val expression = NativeScalarOperation("add", 4, listOf("a", "b")).toString()
            val source = directory.resolve("Scalar.java")
            Files.writeString(source, "public class Scalar { public static int add(int a, int b) { return $expression; } }")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-proc:none", "-d", directory.toString(), source.toString()))
            URLClassLoader(arrayOf(directory.toUri().toURL()), null).use { loader ->
                val add = loader.loadClass("Scalar").getMethod("add", Integer.TYPE, Integer.TYPE)
                val values = listOf(Int.MIN_VALUE, -1, 0, 1, Int.MAX_VALUE)
                for (a in values) for (b in values) assertEquals(a + b, add.invoke(null, a, b), "$a + $b")
            }
        } finally {
            directory.toFile().deleteRecursively()
        }
    }
    @Test fun emittedIntegerTreesPreserveWidthPrecedenceAndUnsignedSelection() {
        val directory = Files.createTempDirectory("native-integer-tree-test")
        fun op(name: String, vararg args: Any) = NativeScalarOperation("integer:$name", 4, args.toList())
        try {
            val tree = op("sub", op("imul", op("xor", "a", -72837), op("add", "b", 73931)),
                op("or", op("and", "a", "b"), op("shr", "a", "b")))
            val choose = NativeScalarOperation("integerSelect:b", 4, listOf("a", "b", tree, op("sar", "a", "b")))
            val source = directory.resolve("Scalar.java")
            Files.writeString(source, "public class Scalar { public static int tree(int a, int b) { return $tree; } public static int choose(int a, int b) { return $choose; } }")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-proc:none", "-d", directory.toString(), source.toString()))
            URLClassLoader(arrayOf(directory.toUri().toURL()), null).use { loader ->
                val cls = loader.loadClass("Scalar")
                val calculate = cls.getMethod("tree", Integer.TYPE, Integer.TYPE)
                val select = cls.getMethod("choose", Integer.TYPE, Integer.TYPE)
                val values = listOf(Int.MIN_VALUE, -73931, -33, -1, 0, 1, 31, 32, 72837, Int.MAX_VALUE)
                for (a in values) for (b in values) {
                    val expected = ((a xor -72837) * (b + 73931)) - ((a and b) or (a ushr b))
                    assertEquals(expected, calculate.invoke(null, a, b), "tree($a, $b)")
                    assertEquals(if (Integer.compareUnsigned(a, b) < 0) expected else a shr b,
                        select.invoke(null, a, b), "choose($a, $b)")
                }
            }
        } finally {
            directory.toFile().deleteRecursively()
        }
    }

    @Test fun emittedNativeWordArithmeticPreservesTheHighProductBits() {
        val code = listOf("call 100", "movsxd rsi, eax", "imul rsi, rsi, 0x66666667", "sar rsi, 33",
            "mov esi, esi", "mov edx, eax", "shr edx, 31", "add esi, edx", "mov edx, esi", "shl edx, 2",
            "add edx, esi", "mov ecx, eax", "sub ecx, edx", "ret")
        val flow = io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.create(code.mapIndexed { n, text ->
            io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        val values = io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues(flow, { true })
        fun render(value: io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues.Value): Any = when (value) {
            is io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues.Value.Constant -> value.value
            is io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues.Value.WideConstant -> "${value.value}L"
            is io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues.Value.Call -> "x"
            is io.vlinx.image.analyzer.ir1.analysis.NativeConditionalValues.Value.Operation ->
                NativeScalarOperation("integer:" + value.operation, value.bytes, value.arguments.map(::render))
            else -> error("Unexpected proof: $value")
        }
        val expression = render(assertNotNull(values.value(13, "ecx")))
        val directory = Files.createTempDirectory("native-word-test")
        try {
            val source = directory.resolve("Scalar.java")
            Files.writeString(source, "public class Scalar { public static int remainder(int x) { return $expression; } }")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-proc:none", "-d", directory.toString(), source.toString()))
            URLClassLoader(arrayOf(directory.toUri().toURL()), null).use { loader ->
                val remainder = loader.loadClass("Scalar").getMethod("remainder", Integer.TYPE)
                for (x in listOf(Int.MIN_VALUE, Int.MAX_VALUE) + (-101..101))
                    assertEquals(x % 5, remainder.invoke(null, x), "remainder($x)")
            }
        } finally {
            directory.toFile().deleteRecursively()
        }
    }

}
