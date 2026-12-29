package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ClassLiterals
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class ClassLiteralsTest {
    @TempDir lateinit var directory: Path

    @Test fun emittedConstantsCompileAndKeepClassIdentityWithoutInitializingTheClass() {
        fun literal(name: String) = assertNotNull(ClassLiterals.expression(name) {
            if (it == "java.util.Map\$Entry") "java.util.Map.Entry" else it
        })
        val source = """
            public class Fixture {
                static int initialized;
                public static Class<?>[] run() {
                    return new Class<?>[] { ${listOf("L", "I", "[[I", "[Ljava.lang.String;", "java.util.Map\$Entry", "void").joinToString { literal(it) }} };
                }
                public static int count() { return initialized; }
            }
            class L { static { Fixture.initialized++; } }
            class I { static { Fixture.initialized++; } }
        """.trimIndent()
        val file = directory.resolve("Fixture.java").toFile().also { it.writeText(source) }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), file.path), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            val fixture = loader.loadClass("Fixture")
            val classes = fixture.getMethod("run").invoke(null) as Array<*>
            assertEquals(listOf("L", "I", "[[I", "[Ljava.lang.String;", "java.util.Map\$Entry", "void"),
                classes.map { (it as Class<*>).name })
            assertSame(loader.loadClass("L"), classes[0])
            assertEquals(0, fixture.getMethod("count").invoke(null))
        }
    }

    @Test fun malformedDescriptorsAndUnavailableSourceNamesRemainUnsupported() {
        for (name in listOf("[V", "[", "[Q", "[[java.lang.String", "[Ljava.lang.String", "[L;"))
            assertNull(ClassLiterals.expression(name) { it.takeIf(String::isNotEmpty) }, name)
        assertNull(ClassLiterals.expression("hidden.Unavailable") { null })
        assertNull(ClassLiterals.expression("[Lhidden.Unavailable;") { null })
    }
}
