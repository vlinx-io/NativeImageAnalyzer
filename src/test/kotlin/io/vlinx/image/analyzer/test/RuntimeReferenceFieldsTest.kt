package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.core.RuntimeReferenceFields
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class RuntimeReferenceFieldsTest {
    @TempDir lateinit var directory: Path

    private fun getter(owner: String = "library.Event", descriptor: String = "Ljava/lang/Object;") =
        PlatformBytecode.Method("read", "()$descriptor", 1, listOf(
            PlatformBytecode.Instruction(0, 42),
            PlatformBytecode.Instruction(1, 180, PlatformBytecode.Member(owner, "payload", descriptor)),
            PlatformBytecode.Instruction(4, 176)))

    @Test fun onlyAnExactDirectReferenceReadCanNameTheSlot() {
        val method = getter()
        assertEquals(RuntimeReferenceFields.Field("library.Event", "payload", "java.lang.Object"),
            RuntimeReferenceFields.pureGetter("library.Event", method))
        assertNotNull(RuntimeReferenceFields.pureGetter("library.Event", getter(descriptor = "[I")))
        assertNull(RuntimeReferenceFields.pureGetter("library.Parent", method))
        for (access in listOf(9, 0x21, 0x401))
            assertNull(RuntimeReferenceFields.pureGetter("library.Event", method.copy(access = access)))
        assertNull(RuntimeReferenceFields.pureGetter("library.Event", method.copy(descriptor = "(I)Ljava/lang/Object;")))
        assertNull(RuntimeReferenceFields.pureGetter("library.Event", getter(descriptor = "I")))
        val virtual = method.copy(instructions = listOf(method.instructions[0],
            PlatformBytecode.Instruction(1, 182, method.instructions[1].member), method.instructions[2]))
        assertNull(RuntimeReferenceFields.pureGetter("library.Event", virtual))
        assertNull(RuntimeReferenceFields.pureGetter("library.Event", method.copy().also { it.hasExceptionHandlers = true }))
        assertNull(RuntimeReferenceFields.pureGetter("library.Event", method.copy(instructions = method.instructions + PlatformBytecode.Instruction(5, 177))))
    }

    private fun compiledBridge(): URLClassLoader {
        val source = directory.resolve("Bridge.java")
        Files.writeString(source, """
            public class Bridge {
                public static Object read(Object value, Class<?> owner, String name, Class<?> type) {
                    return ${RuntimeReferenceFields.helper}(value, owner, name, type);
                }
                public static class Event extends java.util.EventObject {
                    public Object source = "shadow";
                    public Event(Object original) { super(original); }
                    public Object getSource() { throw new AssertionError("must not invoke a virtual getter"); }
                }
                public static class Holder {
                    public static Object global = "static";
                    public int integer = 7;
                    public volatile Object value;
                    public final Object fixed;
                    public Holder(Object value) { this.value = value; this.fixed = value; }
                }
                ${RuntimeReferenceFields.declaration}
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        return URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader)
    }

    @Test fun directReadPreservesHiddenFieldIdentityWithoutDispatchOrModuleOpens() {
        compiledBridge().use { loader ->
            val read = loader.loadClass("Bridge").getMethod("read", Any::class.java, Class::class.java, String::class.java, Class::class.java)
            val event = loader.loadClass("Bridge\$Event")
            val first = Any(); val second = Any()
            val a = event.getConstructor(Any::class.java).newInstance(first)
            val b = event.getConstructor(Any::class.java).newInstance(second)
            assertSame(first, read.invoke(null, a, java.util.EventObject::class.java, "source", Any::class.java))
            assertSame(second, read.invoke(null, b, java.util.EventObject::class.java, "source", Any::class.java))
            assertEquals("shadow", read.invoke(null, a, event, "source", Any::class.java))
            val holder = loader.loadClass("Bridge\$Holder")
            val value = holder.getConstructor(Any::class.java).newInstance(first)
            assertSame(first, read.invoke(null, value, holder, "fixed", Any::class.java))
            assertSame(first, read.invoke(null, value, holder, "value", Any::class.java))
            holder.getField("value").set(value, second)
            assertSame(second, read.invoke(null, value, holder, "value", Any::class.java))
            holder.getField("value").set(value, null)
            assertNull(read.invoke(null, value, holder, "value", Any::class.java))
        }
    }

    @Test fun invalidContractsFailBeforeAnyMemoryRead() {
        compiledBridge().use { loader ->
            val read = loader.loadClass("Bridge").getMethod("read", Any::class.java, Class::class.java, String::class.java, Class::class.java)
            val holder = loader.loadClass("Bridge\$Holder")
            val value = holder.getConstructor(Any::class.java).newInstance(Any())
            fun failure(receiver: Any?, owner: Class<*>, name: String, type: Class<*>) =
                assertFailsWith<InvocationTargetException> { read.invoke(null, receiver, owner, name, type) }.cause
            assertIs<NullPointerException>(failure(null, holder, "value", Any::class.java))
            assertIs<IllegalArgumentException>(failure(Any(), holder, "value", Any::class.java))
            assertIs<LinkageError>(failure(value, holder, "global", Any::class.java))
            assertIs<LinkageError>(failure(value, holder, "integer", Int::class.javaPrimitiveType!!))
            assertIs<LinkageError>(failure(value, holder, "value", String::class.java))
            assertIs<LinkageError>(failure(value, holder, "missing", Any::class.java))
        }
    }
}
