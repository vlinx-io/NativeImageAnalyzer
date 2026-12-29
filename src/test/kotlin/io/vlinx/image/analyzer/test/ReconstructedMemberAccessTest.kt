package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReconstructedMemberAccess
import io.vlinx.image.analyzer.core.ConstructorDeclarations
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class ReconstructedMemberAccessTest {
    @TempDir lateinit var directory: Path

    @Test fun inheritedStorageAndAllocationCompileAcrossPackagesAndExecute() {
        val access = ReconstructedMemberAccess()
        access.field("model.Child", 12, "app.Main")
        access.allocation("model.Child", "app.Main")
        val parentField = access.fieldModifier("base.Parent", 12) { _, _ -> "base.Parent" }
        val parentCtor = access.allocationModifier("base.Parent") { c, p -> c == "model.Child" && p == "base.Parent" }
        val childCtor = access.allocationModifier("model.Child") { _, _ -> false }
        val files = mapOf(
            "base/Parent.java" to "package base; public class Parent { ${parentField}int f_c; ${parentCtor}Parent() {} }",
            "model/Child.java" to "package model; public class Child extends base.Parent { ${childCtor}Child() {} }",
            "app/Main.java" to "package app; public class Main { public static int run() { model.Child x = new model.Child(); x.f_c = 37; return x.f_c * 3; } }"
        ).map { (name, code) -> directory.resolve(name).toFile().also { it.parentFile.mkdirs(); it.writeText(code) } }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), *files.map { it.path }.toTypedArray()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            assertEquals(111, it.loadClass("app.Main").getMethod("run").invoke(null))
        }
    }

    @Test fun unrelatedOffsetsUnknownOwnersAndSamePackageRemainUnchanged() {
        val access = ReconstructedMemberAccess()
        access.field("same.Cell", 4, "same.Other")
        access.field("other.Cell", 8, "app.Main")
        access.allocation("same.Cell", "same.Other")
        assertEquals("", access.fieldModifier("same.Cell", 4) { r, _ -> r })
        assertEquals("", access.fieldModifier("other.Cell", 4) { r, _ -> r })
        assertEquals("", access.fieldModifier("other.Cell", 8) { _, _ -> null })
        assertEquals("", access.allocationModifier("same.Cell") { _, _ -> false })
        assertEquals("", access.allocationModifier("unrelated.Parent") { _, _ -> false })
        assertEquals("public ", access.fieldModifier("other.Cell", 8) { r, _ -> r })
    }

    @Test fun declarationOwnerIsResolvedAfterAllAccessEvidence() {
        val access = ReconstructedMemberAccess()
        access.field("p.Leaf", 4, "p.User")
        assertEquals("", access.fieldModifier("p.Leaf", 4) { r, _ -> r })
        assertEquals("public ", access.fieldModifier("q.Base", 4) { _, _ -> "q.Base" })
        assertEquals("", access.fieldModifier("p.Leaf", 4) { _, _ -> "q.Base" })
    }

    @Test fun mappedOverloadsKeepIndependentAccessRequirements() {
        val access = ReconstructedMemberAccess()
        access.method(101, "model.Work", "app.Main")
        access.method(102, "model.Work", "model.Helper")
        assertEquals("public ", access.methodModifier(101))
        assertEquals("", access.methodModifier(102))
        assertEquals("", access.methodModifier(103))
        access.method(102, "model.Work", "other.Main")
        assertEquals("public ", access.methodModifier(102))
    }

    @Test fun directConstructorAccessAppliesToFactoryBodyAtAnotherAddressAndCompiles() {
        val access = ReconstructedMemberAccess()
        val declarations = ConstructorDeclarations()
        declarations.record("model.Box", 200, "Box(int n) { value = n * 7; }", true, listOf("int"))
        // The direct call has its own native address, not the factory's 200.
        access.method(100, "model.Box", "app.Main")
        access.constructor("model.Box", listOf("int"), "app.Main")
        assertEquals("", access.methodModifier(200))
        val constructor = declarations.forOwner("model.Box") { access.constructorModifier("model.Box", it) }.single()
        val files = mapOf(
            "model/Box.java" to "package model; public class Box { public int value; $constructor }",
            "app/Main.java" to "package app; public class Main { public static int run() { return new model.Box(6).value; } }"
        ).map { (name, code) -> directory.resolve(name).toFile().also { it.parentFile.mkdirs(); it.writeText(code) } }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), *files.map { it.path }.toTypedArray()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            assertEquals(42, it.loadClass("app.Main").getMethod("run").invoke(null))
        }
    }

    @Test fun constructorVisibilityKeepsOwnersAndParameterOverloadsIndependent() {
        val access = ReconstructedMemberAccess()
        access.constructor("model.Box", listOf("int"), "app.Main")
        access.constructor("model.Box", listOf("java.lang.String"), "model.Factory")
        assertEquals("public ", access.constructorModifier("model.Box", listOf("int")))
        assertEquals("", access.constructorModifier("model.Box", listOf("java.lang.String")))
        assertEquals("", access.constructorModifier("model.Box", listOf("long")))
        assertEquals("", access.constructorModifier("other.Box", listOf("int")))
        assertEquals("", access.constructorModifier("model.Box", emptyList()))
    }
}
