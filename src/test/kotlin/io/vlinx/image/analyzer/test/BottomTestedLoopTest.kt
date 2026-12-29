package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.BottomTestedLoop
import org.junit.jupiter.api.Test
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class BottomTestedLoopTest {
    private fun execute(hasContinuation: Boolean) {
        val code = StringBuilder("public class LoopFixture { public static String run(int limit) { int i = 0; int value = 7; StringBuilder result = new StringBuilder();\n")
        if (!hasContinuation) code.appendLine("int next;")
        BottomTestedLoop.emit(0, "next <= limit", "next > limit", hasContinuation,
            line = { _, text -> code.appendLine(text) },
            body = { code.appendLine("result.append(value).append(',');") },
            guard = { code.appendLine(if (hasContinuation) "int next = ++i;" else "next = ++i;") },
            continuation = { if (hasContinuation) code.appendLine("value = value * 31 + next;") })
        code.appendLine("return result.append(':').append(value).toString(); } }")
        val dir = Files.createTempDirectory("nia-bottom-loop")
        try {
            val file = dir.resolve("LoopFixture.java")
            Files.writeString(file, code)
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, file.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL())).use { loader ->
                val method = loader.loadClass("LoopFixture").getMethod("run", Int::class.javaPrimitiveType)
                for (limit in listOf(-5, 0, 1, 2, 20)) {
                    var value = 7
                    val expected = StringBuilder()
                    for (i in 0..maxOf(0, limit)) {
                        expected.append(value).append(',')
                        if (hasContinuation && i < limit) value = value * 31 + i + 1
                    }
                    expected.append(':').append(value)
                    assertEquals(expected.toString(), method.invoke(null, limit))
                }
            }
        } finally { dir.toFile().deleteRecursively() }
    }

    @Test fun continuingSideEffectsFollowTheGuardAndSkipTheExitIteration() = execute(true)
    @Test fun emptyContinuingEdgeUsesTheBottomTest() = execute(false)
}
