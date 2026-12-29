package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ConstructorSuperChain
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping.ResolvedInlineFrame
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class ConstructorSuperChainTest {
    private fun init(type: String) = ResolvedInlineFrame(type, "<init>", 10)

    @Test fun followsEveryUserSuperclassToThePlatformConstructor() {
        val platform = init("java.lang.Exception")
        val frames = listOf(init("java.lang.Throwable"), platform, init("Base"), init("Middle"), init("Child"))
        assertEquals(listOf(platform), ConstructorSuperChain.platformFrames("Child",
            listOf("Middle", "Base", "java.lang.Exception"), listOf(frames)))
    }

    @Test fun missingOrUnrelatedAncestorFramesDoNotProveInitialization() {
        for (middle in listOf(init("Unrelated"), ResolvedInlineFrame("Base", "helper", 10)))
            assertTrue(ConstructorSuperChain.platformFrames("Child", listOf("Base", "java.lang.Exception"),
                listOf(listOf(init("java.lang.Exception"), middle, init("Child")))).isEmpty())
        assertTrue(ConstructorSuperChain.platformFrames("Child", listOf("Base", "java.lang.Exception"),
            listOf(listOf(init("java.lang.Exception"), init("Child")))).isEmpty())
    }

    @Test fun evidenceCannotBeSplicedAcrossDifferentInlineStacks() {
        assertTrue(ConstructorSuperChain.platformFrames("Child", listOf("Base", "java.lang.Exception"),
            listOf(listOf(init("java.lang.Exception"), init("Base")), listOf(init("Base"), init("Child")))).isEmpty())
    }

    @TempDir lateinit var directory: Path

    @Test fun allocationBridgePreservesThrowableStateWithoutRunningUserNoArgBody() {
        val source = directory.resolve("AllocationBridgeFixture.java").toFile()
        source.writeText("""
            public class AllocationBridgeFixture {
                static int calls;
                static class Fault extends Exception {
                    int code;
                    Fault() { calls++; code = 99; }
                    ${ConstructorSuperChain.members("Fault", null).joinToString("\n")}
                }
                public static boolean run() {
                    Fault f = ${ConstructorSuperChain.allocation("Fault")};
                    if (calls != 0 || f.code != 0 || f.getCause() != null ||
                        f.getStackTrace().length == 0 || f.getSuppressed().length != 0) return false;
                    f.code = 7;
                    Exception cause = new Exception();
                    f.initCause(cause);
                    f.addSuppressed(new Exception());
                    Fault ordinary = new Fault();
                    return f.code == 7 && f.getCause() == cause && f.getSuppressed().length == 1 &&
                        calls == 1 && ordinary.code == 99;
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            assertEquals(true, loader.loadClass("AllocationBridgeFixture").getMethod("run").invoke(null))
        }
    }

    @Test fun bridgesPreservePlatformInitializationAndBypassRealUserConstructors() {
        val source = directory.resolve("BridgeFixture.java").toFile()
        source.writeText("""
            public class BridgeFixture {
                static int calls;
                static class Platform { int initialized; Platform() { initialized = 7; } }
                static class Base extends Platform {
                    Base() { calls++; }
                    Base(long value) { calls += 10; }
                    ${ConstructorSuperChain.members("Base", null).joinToString("\n")}
                }
                static class Middle extends Base {
                    Middle() { calls += 100; }
                    ${ConstructorSuperChain.members("Middle", "Base").joinToString("\n")}
                }
                static class Child extends Middle {
                    long value;
                    Child(long value) { ${ConstructorSuperChain.call("Middle")} this.value = value; }
                }
                public static long run() {
                    Child c = new Child(19);
                    int before = calls;
                    new Base(); new Base(2); new Middle();
                    return c.value + c.initialized * 100 + before * 10000L + calls * 1000000L;
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            assertEquals(112000719L, loader.loadClass("BridgeFixture").getMethod("run").invoke(null))
        }
    }
}
