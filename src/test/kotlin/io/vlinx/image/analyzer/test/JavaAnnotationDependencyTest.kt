package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class JavaAnnotationDependencyTest {
    @TempDir lateinit var directory: Path

    @Test fun incompleteAnnotationDoesNotShadowOriginalElementsDefaultsOrRetention() {
        val api = directory.resolve("api").toFile().also { it.mkdirs() }
        val generated = directory.resolve("generated").toFile().also { it.mkdirs() }
        val declaration = api.resolve("Mark.java").also { it.writeText("""
            package example;
            @java.lang.annotation.Retention(java.lang.annotation.RetentionPolicy.RUNTIME)
            public @interface Mark { String value(); int count() default 7; }
        """.trimIndent()) }
        val errors = ByteArrayOutputStream()
        val compiler = ToolProvider.getSystemJavaCompiler()
        assertEquals(0, compiler.run(null, null, errors, "-proc:none", "-d", api.path, declaration.path), errors.toString())
        val placeholder = generated.resolve("Mark.java").also {
            it.writeText(assertNotNull(ClassCodeGenerator.annotationDependencySource("example.Mark", 0x2601)))
        }
        val use = generated.resolve("Use.java").also {
            it.writeText("package example; @Mark(\"real\") public class Use {}")
        }
        assertEquals(0, compiler.run(null, null, errors, "-proc:none", "-cp", api.path, "-d", generated.path,
            placeholder.path, use.path), errors.toString())
        assertFalse(generated.resolve("example/Mark.class").exists())
        URLClassLoader(arrayOf(generated.toURI().toURL(), api.toURI().toURL()), javaClass.classLoader).use { loader ->
            val type = loader.loadClass("example.Use")
            assertEquals(0, type.declaredMethods.size)
            val mark = type.declaredAnnotations.single()
            assertEquals("real", mark.annotationClass.java.getMethod("value").invoke(mark))
            assertEquals(7, mark.annotationClass.java.getMethod("count").invoke(mark))
        }
    }

    @Test fun ordinaryClassAnnotationsDoNotRequireAnEmittedMethodBody() {
        assertTrue(ClassCodeGenerator.classAnnotationsSupported(1))
        assertTrue(ClassCodeGenerator.classAnnotationsSupported(0x401)) // abstract source class
        for (flags in listOf(null, 0x1011, 0x601, 0x2601))
            assertFalse(ClassCodeGenerator.classAnnotationsSupported(flags))
        assertNull(ClassCodeGenerator.annotationDependencySource("example.Regular", 1))
    }
}
