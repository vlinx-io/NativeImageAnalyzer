package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir0.analysis.data.NativeScalarOperation
import io.vlinx.image.analyzer.ir1.analysis.InsnWriteEffects
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.math.BigInteger
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.io.path.writeText
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeScalarOperationTest {
    @TempDir lateinit var directory: Path

    @Test fun emittedProductsMatchFullPrecisionSignedAndUnsignedReference() {
        val operations = listOf("multiply", "signedHigh", "unsignedHigh")
        val methods = (listOf(4, 8).flatMap { bytes -> operations.map { operation ->
            "public static ${if (bytes == 4) "int" else "long"} ${operation}$bytes(long a, long b) { return ${NativeScalarOperation(operation, bytes, listOf("a", "b"))}; }"
        } }).joinToString("\n")
        val source = directory.resolve("Products.java")
        source.writeText("public class Products { $methods }")
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, "-proc:none", "-d", directory.toString(), source.toString()))
        URLClassLoader(arrayOf(directory.toUri().toURL())).use { loader ->
            val klass = loader.loadClass("Products")
            val edge = listOf(0L, 1L, -1L, Long.MIN_VALUE, Long.MAX_VALUE, Int.MIN_VALUE.toLong(), Int.MAX_VALUE.toLong(), 0xffffffffL)
            val random = java.util.Random(5713)
            val pairs = edge.flatMap { a -> edge.map { b -> a to b } } + List(128) { random.nextLong() to random.nextLong() }
            for (bytes in listOf(4, 8)) for (operation in operations) {
                val method = klass.getMethod(operation + bytes, java.lang.Long.TYPE, java.lang.Long.TYPE)
                val bits = bytes * 8; val mask = BigInteger.ONE.shiftLeft(bits).subtract(BigInteger.ONE)
                for ((rawA, rawB) in pairs) {
                    val a = if (bytes == 4) rawA.toInt().toLong() else rawA
                    val b = if (bytes == 4) rawB.toInt().toLong() else rawB
                    var left = BigInteger.valueOf(a); var right = BigInteger.valueOf(b)
                    if (operation == "unsignedHigh") { left = left.and(mask); right = right.and(mask) }
                    var expected = left.multiply(right)
                    if (operation != "multiply") expected = expected.shiftRight(bits)
                    val scalar = if (bytes == 4) expected.toInt().toLong() else expected.toLong()
                    assertEquals(scalar, (method.invoke(null, rawA, rawB) as Number).toLong(), "$operation/$bits ($rawA, $rawB)")
                }
            }
        }
    }

    @Test fun multiplyDefinesButDoesNotReadTheOldHighHalf() {
        assertFalse("rdx" in InsnWriteEffects.of("imul", "r8", false)!!.reads)
        assertTrue("rdx" in InsnWriteEffects.of("imul", "rdx", false)!!.reads)
        assertTrue("rdx" in InsnWriteEffects.of("mul", "qword ptr [rdx]", false)!!.reads)
        assertTrue("rdx" in InsnWriteEffects.of("idiv", "r8", false)!!.reads)
    }
}
