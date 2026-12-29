package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.core.Loc
import io.vlinx.image.analyzer.core.RuntimeMethodSignatures
import org.junit.jupiter.api.Test
import kotlin.test.*

class RuntimeMethodSignaturesTest {
    @Test fun fullFactoryDigestBindsOverloadsWithoutLinesButNeverSuppliesMissingArguments() {
        val owner = "org.springframework.beans.factory.support.RootBeanDefinition"
        val stub = "RootBeanDefinition_constructor_084461b04f17ba73089edee9f4a044718780e2ac"
        fun ctor(descriptor: String, access: Int = 1) = PlatformBytecode.Method("<init>", descriptor, access, emptyList())
        val declaration = ctor("(Ljava/lang/Class;)V")
        val holder = "com.oracle.svm.core.code.FactoryMethodHolder"
        val overloads = listOf(ctor("()V"), declaration, ctor("(Ljava/lang/String;)V"))
        val bound = RuntimeMethodSignatures.factory(owner, stub, holder, overloads) { true }!!
        assertEquals(listOf("java.lang.Class"), bound.params)
        assertEquals(listOf(Loc.Reg("rdi") to "java.lang.Class"), bound.locations())
        assertEquals(owner, bound.returnType)
        assertNull(RuntimeMethodSignatures.factory(owner, stub, holder, overloads) { false })
        assertNull(RuntimeMethodSignatures.factory(owner, stub, holder, overloads + declaration) { true })
        assertNull(RuntimeMethodSignatures.factory("different.RootBeanDefinition", stub, holder, overloads) { true })
        assertNull(RuntimeMethodSignatures.factory(owner, stub.dropLast(1) + "0", holder, overloads) { true })
        for (wrongHolder in listOf("com.oracle.svm.core.code.FactoryThrowMethodHolder", "user.FactoryMethodHolder", ""))
            assertNull(RuntimeMethodSignatures.factory(owner, stub, wrongHolder, overloads) { true })
        for (access in listOf(0, 2, 4, 9, 0x401))
            assertNull(RuntimeMethodSignatures.factory(owner, stub, holder, listOf(ctor(declaration.descriptor, access))) { true })
    }

    private fun method(descriptor: String = "()I", access: Int = 1, lines: Set<Int> = setOf(10, 11)) =
        PlatformBytecode.Method("read", descriptor, access, emptyList()).also { it.sourceLines = lines }

    @Test fun instanceAndStaticCallsKeepTheirActualReceiverContract() {
        val instance = RuntimeMethodSignatures.select("library.Counter", "read", listOf(method()), setOf(10, 11)) { true }!!
        assertFalse(instance.isStatic)
        assertEquals(emptyList(), instance.params)
        assertEquals(listOf(Loc.Reg("rdi") to "library.Counter"), instance.locations())
        val static = RuntimeMethodSignatures.select("library.Counter", "read",
            listOf(method("(Llibrary/Counter;)I", 9)), setOf(10, 11)) { true }!!
        assertTrue(static.isStatic)
        assertEquals(listOf("library.Counter"), static.params)
        assertEquals(instance.locations(), static.locations())
    }

    @Test fun ambiguityMissingLinesAndConflictingNativeAbiAreRejected() {
        fun select(methods: List<PlatformBytecode.Method>, lines: Set<Int> = setOf(10, 11)) =
            RuntimeMethodSignatures.select("library.Counter", "read", methods, lines) { true }
        assertNull(select(listOf(method(), method("(I)I"))))
        assertNull(select(listOf(method()), emptySet()))
        assertNull(select(listOf(method()), setOf(10)))
        assertNull(select(listOf(method()), setOf(10, 12)))
        assertNull(select(listOf(method()), setOf(-1, 10, 11)))
        assertNull(select(listOf(method(access = 2))))
        assertNull(select(listOf(method(access = 0x401))))
        assertNull(RuntimeMethodSignatures.select("library.Counter", "read", listOf(method()), setOf(10, 11)) { false })
        val distinct = select(listOf(method(), method("(I)I", lines = setOf(20, 21))))!!
        assertEquals("()I", distinct.descriptor)
    }

    @Test fun constructorFactoryHasNoReceiverButDirectConstructorDoes() {
        val method = method("(Ljava/lang/Class;)V").copy(name = "<init>").also { it.sourceLines = setOf(10, 11) }
        val direct = RuntimeMethodSignatures.constructor("library.Bean", listOf(method), setOf(10, 11), false) { true }!!
        assertFalse(direct.isStatic)
        assertEquals("void", direct.returnType)
        assertEquals(listOf("library.Bean", "java.lang.Class"), direct.locations().map { it.second })
        val factory = RuntimeMethodSignatures.constructor("library.Bean", listOf(method), setOf(10, 11), true) { true }!!
        assertTrue(factory.isStatic)
        assertEquals("library.Bean", factory.returnType)
        assertEquals(listOf("java.lang.Class"), factory.locations().map { it.second })
        assertNull(RuntimeMethodSignatures.constructor("library.Bean", listOf(method), setOf(10), true) { true })
        assertNull(RuntimeMethodSignatures.constructor("library.Bean", listOf(method), setOf(10, 11), true) { false })
        for (invalid in listOf(method.copy(access = 9), method.copy(descriptor = "()I"), method.copy(name = "<clinit>"))) {
            invalid.sourceLines = setOf(10, 11)
            assertNull(RuntimeMethodSignatures.constructor("library.Bean", listOf(invalid), setOf(10, 11), true) { true })
        }
    }
}
