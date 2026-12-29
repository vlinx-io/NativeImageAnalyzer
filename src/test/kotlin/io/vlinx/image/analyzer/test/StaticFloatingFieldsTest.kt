package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.StaticFloatingFields
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class StaticFloatingFieldsTest {
    @TempDir lateinit var directory: Path

    @Test fun widthAloneDoesNotProveFloatingStorageAndConflictsAreRejected() {
        assertEquals("int", StaticFloatingFields.type(4, emptySet()))
        assertEquals("long", StaticFloatingFields.type(8, emptySet()))
        assertEquals("float", StaticFloatingFields.type(4, setOf(4)))
        assertEquals("double", StaticFloatingFields.type(8, setOf(8)))
        assertEquals("long", StaticFloatingFields.type(4, emptySet(), "long"))
        assertEquals("float", StaticFloatingFields.type(4, setOf(4), "int"))
        assertEquals("double", StaticFloatingFields.type(8, setOf(8), "long"))
        assertNull(StaticFloatingFields.type(4, setOf(8)))
        assertNull(StaticFloatingFields.type(8, setOf(4, 8)))
        assertNull(StaticFloatingFields.type(2, setOf(2)))
    }

    @Test fun dynamicStoresPreserveFloatingBitsInsteadOfConvertingTheirIntegerValue() {
        val file = directory.resolve("FloatingStorage.java").toFile()
        file.writeText("""
            public class FloatingStorage {
                static float f; static double d;
                public static int floatBits(int bits) {
                    f = ${StaticFloatingFields.fromBits("bits", "float")};
                    return Float.floatToRawIntBits(f);
                }
                public static long doubleBits(long bits) {
                    d = ${StaticFloatingFields.fromBits("bits", "double")};
                    return Double.doubleToRawLongBits(d);
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), file.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            val cls = Class.forName("FloatingStorage", true, loader)
            val f = cls.getMethod("floatBits", Int::class.javaPrimitiveType)
            for (bits in listOf(0, Int.MIN_VALUE, 0x3f400000, 0xc0100000.toInt(), 0x7fc12345))
                assertEquals(bits, f.invoke(null, bits))
            val d = cls.getMethod("doubleBits", Long::class.javaPrimitiveType)
            for (bits in listOf(0L, Long.MIN_VALUE, 0x3ff4000000000000L, 0x400c000000000000L, 0x7ff8123456789abcL))
                assertEquals(bits, d.invoke(null, bits))
        }
    }
}
