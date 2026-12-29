package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.RuntimeEnumInitialization
import io.vlinx.image.analyzer.core.RuntimeEnumSource
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class RuntimeEnumInitializationTest {
    @TempDir lateinit var directory: Path

    private fun invoke(source: String): Any? {
        val file = directory.resolve("Fixture.java").toFile(); file.writeText(source)
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), file.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            return Class.forName("Fixture", true, loader).getMethod("run").invoke(null)
        }
    }

    private fun order(subclassFirst: Boolean): Any? {
        fun holder(name: String, digit: Int) = RuntimeEnumInitialization.holder(name, "Model", listOf(
            "static { Fixture.modeled = Fixture.modeled * 10 + $digit; $name.nia\$ensureInitialized(); }"))
        return invoke("""
            public class Fixture {
                static int original, modeled;
                static class Base {
                    static { One.start(); Two.start(); original = original * 10 + 3; }
                    static void start() {}
                }
                static class One extends Base {
                    static { original = original * 10 + 1; One.start(); }
                    static void start() {}
                }
                static class Two extends Base {
                    static { original = original * 10 + 2; }
                    static void start() {}
                }
                enum Model {
                    A, B;
                    static void nia${'$'}ensureInitialized() {}
                    static { H1.nia${'$'}ensureInitialized(); H2.nia${'$'}ensureInitialized(); modeled = modeled * 10 + 3; }
                    ${holder("H1", 1)}
                    ${holder("H2", 2)}
                }
                public static int run() {
                    ${if (subclassFirst) "One" else "Base"}.start();
                    ${if (subclassFirst) "Model.H1" else "Model"}.nia${'$'}ensureInitialized();
                    return original * 1000 + modeled;
                }
            }
        """.trimIndent())
    }

    @Test fun parentFirstAndReentrantInitializationMatchJvmSubclasses() { assertEquals(123123, order(false)) }
    @Test fun subclassFirstMarksTheSubclassBeforeInitializingItsParent() { assertEquals(231231, order(true)) }

    @Test fun failedSubclassInitializationIsNotRetriedAndStaticCallsUseItsHolder() {
        val holder = RuntimeEnumInitialization.holder("Hidden", "Model", listOf(
            "static { Fixture.attempts++; if (Fixture.attempts > 0) throw new IllegalStateException(); }",
            "static int call() { return 7; }"))
        val call = RuntimeEnumSource.lower("Native\$1.call()", mapOf(
            "Native\$1" to "Model", "Native\$1.call" to "Model.Hidden.call"))
        assertEquals("Model.Hidden.call()", call)
        assertEquals(111, invoke("""
            public class Fixture {
                static int attempts;
                enum Model { A; static void nia${'$'}ensureInitialized() {} $holder }
                public static int run() {
                    int result = 0;
                    try { $call; } catch (ExceptionInInitializerError e) { result += 10; }
                    try { $call; } catch (NoClassDefFoundError e) { result += 100; }
                    return result + attempts;
                }
            }
        """.trimIndent()))
    }
}
