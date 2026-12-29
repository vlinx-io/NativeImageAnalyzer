package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotSame
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.assertFalse

class ImplicitClassCastsTest {
    @TempDir lateinit var directory: Path

    @Test fun creatingAndThrowingForeignCallsKeepDifferentControlContracts() {
        val site = CallSite(17, 31, null)
        val value = Expr.Entry(Loc.Reg("rdi"), 8)
        val target = Expr.Entry(Loc.Reg("rsi"), 8)
        site.env = mapOf(Loc.Reg("rdi") to value, Loc.Reg("rsi") to target)
        val prefix = "com.oracle.svm.core.snippets.ImplicitExceptions."
        val create = ImplicitClassCasts.resolve(prefix + "createClassCastException", site)!!
        val throwing = ImplicitClassCasts.resolve(prefix + "throwNewClassCastExceptionWithArgs", site)!!
        assertEquals("implicit-cast", create.delegation)
        assertEquals("throw-cast", throwing.delegation)
        assertEquals(listOf(value, target), create.args)
        assertEquals(create.args, throwing.args)
        site.env = emptyMap()
        val bare = ImplicitClassCasts.resolve(prefix + "throwNewClassCastException", site)!!
        assertEquals("throw", bare.delegation)
        assertEquals(emptyList(), bare.args)
        assertEquals("<init>", bare.sig.name)
        assertFailsWith<CorePipeline.Unsupported> { ImplicitClassCasts.resolve(prefix + "throwNewClassCastExceptionWithArgs", site) }
        assertNull(ImplicitClassCasts.resolve("application.throwNewClassCastException", site))
        assertNull(ImplicitClassCasts.resolve(prefix + "throwCachedClassCastException", site))
    }

    @Test fun castFailureCannotBeDeferredToAFieldRead() {
        val prefix = "com.oracle.svm.core.snippets.ImplicitExceptions."
        for (name in listOf("createClassCastException", "throwNewClassCastException",
            "throwNewClassCastExceptionWithArgs", "getCachedClassCastException", "throwCachedClassCastException"))
            assertTrue(ImplicitClassCasts.mustPreserve(prefix + name))
        assertFalse(ImplicitClassCasts.mustPreserve("application.throwNewClassCastException"))
        assertFalse(ImplicitClassCasts.mustPreserve(prefix + "createDivisionByZeroException"))
    }

    @Test fun runtimeMessagesPreserveClassArrayAndNonClassTargets() {
        val source = directory.resolve("CastContract.java").toFile()
        source.writeText("""
            public class CastContract {
                ${ImplicitClassCasts.declaration}
                public static ClassCastException create(Object x, Object y) {
                    return ${ImplicitClassCasts.call("x", "y")};
                }
                static int count;
                static Object value() { count = count * 10 + 1; return new int[1]; }
                static Object expected() { count = count * 10 + 2; return String[].class; }
                public static int evaluation() {
                    count = 0;
                    ClassCastException error = ${ImplicitClassCasts.call("value()", "expected()")};
                    return count;
                }
                public static ClassCastException thrownEvaluation() {
                    count = 0;
                    try { throw ${ImplicitClassCasts.call("value()", "expected()")}; }
                    catch (ClassCastException error) {
                        if (count != 12) throw new AssertionError(count);
                        return error;
                    }
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.path), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            val cls = loader.loadClass("CastContract")
            val create = cls.getMethod("create", Any::class.java, Any::class.java)
            fun exception(value: Any, expected: Any?): ClassCastException =
                assertIs<ClassCastException>(create.invoke(null, value, expected))
            assertEquals("java.lang.Integer cannot be cast to java.lang.String", exception(3, String::class.java).message)
            assertEquals("int[] cannot be cast to java.lang.String[]", exception(intArrayOf(1), Array<String>::class.java).message)
            assertEquals("java.lang.String cannot be cast to wanted", exception("x", "wanted").message)
            assertEquals("java.lang.String cannot be cast to null", exception("x", null).message)
            assertNotSame(exception(3, String::class.java), exception(3, String::class.java))
            assertEquals(12, cls.getMethod("evaluation").invoke(null))
            assertEquals("int[] cannot be cast to java.lang.String[]",
                assertIs<ClassCastException>(cls.getMethod("thrownEvaluation").invoke(null)).message)
        }
    }
}
