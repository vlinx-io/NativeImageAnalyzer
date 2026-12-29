package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class LargeMethodEmitterTest {
    @TempDir lateinit var directory: Path

    private fun compiled(source: String, check: (Class<*>) -> Unit) {
        val file = directory.resolve("LargeFixture.java").toFile().also { it.writeText(source) }
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), file.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            check(Class.forName("LargeFixture", true, it))
        }
    }

    @Test fun nativeSizedExpansionCompilesAndRunsWithCapturedParameter() {
        val count = 1200
        val emitter = object : Structurer.Emitter {
            override fun body(node: Long): List<JStmt> = buildList {
                if (node == 0L) add(JStmt.Assign("value", "seed"))
                repeat(16) { add(JStmt.Assign("value", "(value * 31) ^ ${node.toInt() + it}")) }
            }
            override fun edge(from: Long, to: Long) = emptyList<JStmt>()
            override fun terminator(node: Long) = if (node == count - 1L)
                Structurer.Term.Exit(listOf(JStmt.Return("value"))) else Structurer.Term.Goto(node + 1)
        }
        val body = LargeMethodEmitter.emit(0, (0L until count).toList(), emitter, mapOf("value" to "int"), "int", false)
        compiled("public class LargeFixture { public static int run(int seed) { $body } }") { cls ->
            for (seed in listOf(0, 7, Int.MIN_VALUE)) {
                var expected = seed
                repeat(count) { n -> repeat(16) { expected = (expected * 31) xor (n + it) } }
                assertEquals(expected, cls.getMethod("run", Int::class.javaPrimitiveType).invoke(null, seed))
            }
        }
    }

    @Test fun instanceReceiverAndWideReturnRemainPerInvocation() {
        val emitter = object : Structurer.Emitter {
            override fun body(node: Long) = listOf(JStmt.Assign("value", "nia\$receiver.base + arg0"))
            override fun edge(from: Long, to: Long) = emptyList<JStmt>()
            override fun terminator(node: Long) = Structurer.Term.Exit(listOf(JStmt.Return("value")))
        }
        val body = LargeMethodEmitter.emit(0, listOf(0), emitter, mapOf("value" to "long"), "long", true)
        compiled("public class LargeFixture { long base = 7; public long run(long arg0) { $body } }") { cls ->
            val instance = cls.getConstructor().newInstance()
            val run = cls.getMethod("run", Long::class.javaPrimitiveType)
            assertEquals(11L, run.invoke(instance, 4L))
            assertEquals(Long.MIN_VALUE + 7, run.invoke(instance, Long.MIN_VALUE))
        }
    }

    @Test fun backEdgesParallelCopiesCaughtExceptionsAndVoidReturn() {
        val emitter = object : Structurer.Emitter {
            override fun body(node: Long): List<JStmt> = when (node) {
                0L -> listOf(JStmt.Assign("a", "1"), JStmt.Assign("b", "2"))
                2L -> listOf(JStmt.Assign("i", "i + 1"))
                3L -> listOf(JStmt.Try(listOf(JStmt.Eval("Integer.parseInt(\"bad\")")),
                    "NumberFormatException", "ex", listOf(JStmt.Assign("out[0]", "a * 10 + b"))))
                else -> emptyList()
            }
            override fun edge(from: Long, to: Long): List<JStmt> = if (from == 2L) listOf(
                JStmt.Declare("int", "ta", "a"), JStmt.Declare("int", "tb", "b"),
                JStmt.Assign("a", "tb"), JStmt.Assign("b", "ta")) else emptyList()
            override fun terminator(node: Long) = when (node) {
                0L, 2L -> Structurer.Term.Goto(1)
                1L -> Structurer.Term.Cond("i < steps", 2, 3)
                else -> Structurer.Term.Exit(listOf(JStmt.Return(null)))
            }
        }
        val body = LargeMethodEmitter.emit(0, listOf(0, 1, 2, 3), emitter,
            mapOf("a" to "int", "b" to "int", "i" to "int"), "void", false)
        compiled("public class LargeFixture { public static void run(int steps, int[] out) { $body } }") { cls ->
            val run = cls.getMethod("run", Int::class.javaPrimitiveType, IntArray::class.java)
            for (n in listOf(0, 1, 2, 19)) {
                val out = intArrayOf(0)
                run.invoke(null, n, out)
                assertEquals(if (n % 2 == 0) 12 else 21, out[0])
            }
        }
    }
}
