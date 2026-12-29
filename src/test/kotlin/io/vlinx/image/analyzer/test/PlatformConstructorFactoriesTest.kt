package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.PlatformConstructorFactories as F
import io.vlinx.image.analyzer.codegen.PlatformMethodLines as P
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformConstructorFactoriesTest {
    @Test fun parameterizedCompilerNamesIncludeEveryParameterAndArrayDimension() {
        assertEquals("RootBeanDefinition_constructor_084461b04f17ba73089edee9f4a044718780e2ac",
            F.name("org.springframework.beans.factory.support.RootBeanDefinition", listOf("java.lang.Class")))
        assertEquals("BeanInstanceSupplier_constructor_a73247be122ef41a56e5a6d714794c97492b34b8",
            F.name("org.springframework.beans.factory.aot.BeanInstanceSupplier", listOf(
                "org.springframework.beans.factory.aot.BeanInstanceSupplier\$ExecutableLookup",
                "org.springframework.util.function.ThrowingFunction", "org.springframework.util.function.ThrowingBiFunction",
                "java.lang.String[]")))
        val identity = "sample.Outer\$Inner.<init>([[I,[Ljava.lang.String;,boolean,)"
        val digest = java.security.MessageDigest.getInstance("SHA-1").digest(identity.toByteArray())
            .joinToString("") { "%02x".format(it.toInt() and 255) }
        assertEquals("Outer\$Inner_constructor_$digest", F.name("sample.Outer\$Inner",
            listOf("int[][]", "java.lang.String[]", "boolean")))
        for (invalid in listOf("void", "void[]", "", "[I", "java/lang/String", "int[", "java.lang.String;"))
            assertNull(F.name("sample.Bean", listOf(invalid)))
    }

    private val owner = "java.util.concurrent.CopyOnWriteArraySet"
    private val actual = "CopyOnWriteArraySet_constructor_fc059b12737d8b25e036a7d7d1b97b0ebd98f8b4"
    @Test fun theNativeCompilerNameBindsTheExactDefaultSignature() {
        assertEquals(actual, F.noArgumentName(owner))
        assertNotEquals(actual, F.noArgumentName("different.package.CopyOnWriteArraySet"))
    }
    @Test fun aUniqueDefaultConstructorCanBeSelectedWithoutInlineSourceLines() {
        val shapes = P.methods(owner)
        assertEquals("()V", assertNotNull(F.select(owner, actual, shapes.map { it.copy(lines = emptySet()) })).descriptor)
        assertNull(F.select(owner, "CopyOnWriteArraySet_constructor_af05b49481be1323a3ee98b31e3fb8ca9bc49b15", shapes))
    }
    @Test fun shortNameOnlyCorruptedDigestsAndDuplicateCandidatesReject() {
        val shapes = P.methods(owner)
        assertNull(F.select("different.package.CopyOnWriteArraySet", actual, shapes))
        assertNull(F.select(owner, actual.dropLast(1) + "0", shapes))
        assertNull(F.select(owner, "CopyOnWriteArraySet_constructor_", shapes))
        assertNull(F.select(owner, actual, shapes + shapes.filter { it.name == "<init>" && it.descriptor == "()V" }))
        assertNull(F.select(owner, actual, shapes.map { it.copy(isStatic = true) }))
    }
    @Test fun parameterizedDeclarationsAndMissingConstructorsCannotMatch() {
        val shapes = P.methods(owner)
        assertNull(F.select(owner, actual, shapes.filter { it.descriptor != "()V" }))
        assertNull(F.select(owner, actual, emptyList()))
        assertNull(F.select(owner, actual, shapes.map { it.copy(name = "different") }))
    }
    @Test fun onlyOrdinaryClassIdentitiesSupplyFactoryNames() {
        for (owner in listOf("", "[Ljava.lang.Object;", "java/lang/Object", "java.lang.Object[]"))
            assertNull(F.noArgumentName(owner))
        assertTrue(F.noArgumentName("sample.Outer\$Inner")!!.startsWith("Outer\$Inner_constructor_"))
    }
}
