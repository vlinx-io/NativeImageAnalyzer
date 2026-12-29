package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.RuntimeDependencies
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarEntry
import java.util.jar.JarOutputStream
import javax.tools.ToolProvider
import kotlin.test.*

class RuntimeDependenciesTest {
    @TempDir lateinit var directory: Path

    private fun compile(sources: Map<String, String>, name: String): Path {
        val root = directory.resolve(name)
        val files = sources.map { (path, text) -> root.resolve(path).toFile().also { it.parentFile.mkdirs(); it.writeText(text) } }
        val classes = root.resolve("classes"); Files.createDirectories(classes)
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", classes.toString(), *files.map { it.path }.toTypedArray()), errors.toString())
        return classes
    }

    private fun jar(classes: Path, name: String): Path = directory.resolve(name).also { output ->
        JarOutputStream(Files.newOutputStream(output)).use { jar ->
            Files.walk(classes).use { files -> files.filter { Files.isRegularFile(it) }.sorted().forEach { file ->
                jar.putNextEntry(JarEntry(classes.relativize(file).toString().replace('\\', '/')))
                Files.copy(file, jar); jar.closeEntry()
            } }
        }
    }

    @Test fun exactOwnersAndHashesKeepApplicationTypesOutsideTheRuntimeIndex() {
        val classes = compile(mapOf("library/Dependency.java" to "package library; public class Dependency {}"), "index")
        val file = jar(classes, "library.jar")
        val resources = directory.resolve("resources.jar")
        JarOutputStream(Files.newOutputStream(resources)).use { jar ->
            jar.putNextEntry(JarEntry("application.properties")); jar.write("answer=42".toByteArray()); jar.closeEntry()
        }
        val index = RuntimeDependencies.Index.read(listOf(file, file, resources))
        assertTrue(index.contains("library.Dependency"))
        assertFalse(index.contains("application.Dependency"))
        assertFalse(index.contains("library.DependencyExtra"))
        assertEquals(2, index.artifacts.size)
        assertEquals(0, index.artifacts.last().classes)
        index.verify()
        Files.write(file, byteArrayOf(1), java.nio.file.StandardOpenOption.APPEND)
        assertFailsWith<IllegalArgumentException> { index.verify() }
    }

    @Test fun ambiguousProvidersAndNonJarInputsAreRejected() {
        val classes = compile(mapOf("library/Dependency.java" to "package library; public class Dependency {}"), "duplicate")
        val first = jar(classes, "first.jar"); val second = jar(classes, "second.jar")
        assertFailsWith<IllegalArgumentException> { RuntimeDependencies.Index.read(listOf(first, second)) }
        assertFailsWith<IllegalArgumentException> { RuntimeDependencies.Index.read(emptyList()) }
        assertFailsWith<IllegalArgumentException> { RuntimeDependencies.Index.read(listOf(classes)) }
    }

    @Test fun linkageBytesAreReadWithoutExecutingTheDependencyAndChangedInputsAreRejected() {
        val classes = compile(mapOf("library/Dependency.java" to """package library;
            public class Dependency {
                static { if (true) throw new AssertionError("must not initialize during analysis"); }
                public int read() { return 3; }
                public static int forward(Dependency value) { return value.read(); }
            }
        """), "linkage")
        val file = jar(classes, "linkage.jar")
        val index = RuntimeDependencies.Index.read(listOf(file))
        assertNull(index.methods("application.Dependency"))
        val methods = index.methods("library.Dependency")!!
        assertEquals("()I", methods.single { it.name == "read" }.descriptor)
        assertEquals(0, methods.single { it.name == "read" }.access and 8)
        assertEquals(8, methods.single { it.name == "forward" }.access and 8)
        val fresh = RuntimeDependencies.Index.read(listOf(file))
        Files.write(file, byteArrayOf(1), java.nio.file.StandardOpenOption.APPEND)
        assertFailsWith<IllegalArgumentException> { fresh.methods("library.Dependency") }
        assertFailsWith<IllegalArgumentException> { index.verify() }
    }

    @Test fun emittedInitializationRunsOnceAtTheCallAndPreservesFailurePropagation() {
        val helper = RuntimeDependencies.initializerDeclaration
        val classes = compile(mapOf(
            "library/Tracker.java" to "package library; public class Tracker { public static int count; }",
            "library/Dependency.java" to "package library; public class Dependency { static { Tracker.count++; } }",
            "library/Failure.java" to "package library; public class Failure { static { if (true) throw new IllegalStateException(\"failed\"); } }",
            "application/Restored.java" to """package application; public class Restored {
                public static void initialize() { ${RuntimeDependencies.initializerHelper}("library.Dependency"); }
                public static void fail() { ${RuntimeDependencies.initializerHelper}("library.Failure"); }
                $helper
            }"""
        ), "behavior")
        URLClassLoader(arrayOf(classes.toUri().toURL()), javaClass.classLoader).use { loader ->
            val count = loader.loadClass("library.Tracker").getField("count")
            val restored = loader.loadClass("application.Restored")
            assertEquals(0, count.getInt(null))
            repeat(2) { restored.getMethod("initialize").invoke(null) }
            assertEquals(1, count.getInt(null))
            val first = assertFailsWith<InvocationTargetException> { restored.getMethod("fail").invoke(null) }
            assertIs<ExceptionInInitializerError>(first.cause)
            assertEquals("failed", first.cause?.cause?.message)
            val second = assertFailsWith<InvocationTargetException> { restored.getMethod("fail").invoke(null) }
            assertIs<NoClassDefFoundError>(second.cause)
        }
    }

    @Test fun inaccessibleOwnersInitializeInTheGeneratedCallersLoaderRatherThanTheContextLoader() {
        val classes = compile(mapOf(
            "library/Tracker.java" to "package library; public class Tracker { public static int count; }",
            "library/Hidden.java" to "package library; class Hidden { static { Tracker.count++; } }",
            "library/Container.java" to """package library; public class Container {
                private static class Nested { static { Tracker.count += 10; } }
            }""",
            "application/Restored.java" to """package application; public class Restored {
                public static void initialize(String name) { ${RuntimeDependencies.initializerHelper}(name); }
                ${RuntimeDependencies.initializerDeclaration}
            }"""
        ), "hidden")
        URLClassLoader(arrayOf(classes.toUri().toURL()), javaClass.classLoader).use { first ->
            URLClassLoader(arrayOf(classes.toUri().toURL()), javaClass.classLoader).use { second ->
                val firstCount = first.loadClass("library.Tracker").getField("count")
                val secondCount = second.loadClass("library.Tracker").getField("count")
                val initialize = first.loadClass("application.Restored").getMethod("initialize", String::class.java)
                assertEquals(0, firstCount.getInt(null))
                val previous = Thread.currentThread().contextClassLoader
                try {
                    Thread.currentThread().contextClassLoader = second
                    repeat(2) {
                        initialize.invoke(null, "library.Hidden")
                        initialize.invoke(null, "library.Container\$Nested")
                    }
                    assertEquals(11, firstCount.getInt(null))
                    assertEquals(0, secondCount.getInt(null))
                    second.loadClass("application.Restored").getMethod("initialize", String::class.java)
                        .invoke(null, "library.Hidden")
                    assertEquals(1, secondCount.getInt(null))
                    val missing = assertFailsWith<InvocationTargetException> { initialize.invoke(null, "library.Absent") }
                    assertIs<NoClassDefFoundError>(missing.cause)
                    assertIs<ClassNotFoundException>(missing.cause?.cause)
                } finally { Thread.currentThread().contextClassLoader = previous }
            }
        }
    }

    @Test fun fieldsAndClassSignaturesAreDecodedFromRuntimeJars() {
        val classes = compile(mapOf(
            "library/Fn.java" to "package library; public interface Fn<T, R> { R apply(T t); }",
            "library/ComparatorLike.java" to """package library;
                public class ComparatorLike implements Fn<String, Integer> {
                    public static final ComparatorLike INSTANCE = new ComparatorLike();
                    private int state;
                    @Override public Integer apply(String t) { return t.length(); }
                }"""
        ), "sigfields")
        val jarPath = jar(classes, "sigfields.jar")
        val index = RuntimeDependencies.Index.read(listOf(jarPath))
        val fnSig = index.classSignature("library.Fn")
        assertNotNull(fnSig)
        assertTrue("<T:" in fnSig && "R:" in fnSig)
        val fields = assertNotNull(index.fields("library.ComparatorLike"))
        val instance = fields.single { it.name == "INSTANCE" }
        assertEquals(0x0019, instance.access and 0x0019)
        assertEquals("Llibrary/ComparatorLike;", instance.descriptor)
        assertTrue(fields.any { it.name == "state" && it.descriptor == "I" })
        assertTrue(index.classSignature("library.ComparatorLike")!!.contains("Llibrary/Fn<Ljava/lang/String;Ljava/lang/Integer;>;"))
    }
}
