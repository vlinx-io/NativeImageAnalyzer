package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassCodeGenerator
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class JavaInterfaceInheritanceTest {
    @TempDir lateinit var directory: Path

    @Test fun crossPackageParentsAndHomonymsCompileAndRetainBothContracts() {
        val parents = listOf("left.Contract", "right.Contract", "java.io.Serializable")
        val inheritance = ClassCodeGenerator.interfaceInheritance("interface", parents)
        val enumInheritance = ClassCodeGenerator.interfaceInheritance("enum", listOf("api.Child"))
        val sources = mapOf(
            "left/Contract.java" to "package left; public interface Contract {}",
            "right/Contract.java" to "package right; public interface Contract {}",
            "api/Child.java" to "package api; public interface Child$inheritance {}",
            "model/Value.java" to "package model; public enum Value$enumInheritance { ONE }"
        ).map { (name, text) -> directory.resolve(name).toFile().also { it.parentFile.mkdirs(); it.writeText(text) } }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), *sources.map { it.path }.toTypedArray()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            val child = loader.loadClass("api.Child")
            assertEquals(parents.toSet(), child.interfaces.map { it.name }.toSet())
            val value = loader.loadClass("model.Value").enumConstants.single()
            for (name in parents) assertEquals(true, loader.loadClass(name).isInstance(value), name)
        }
    }
}
