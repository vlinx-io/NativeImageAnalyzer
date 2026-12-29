package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaExceptionMarkers
import org.junit.jupiter.api.Test
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import kotlin.test.assertEquals

class JavaExceptionMarkersTest {
    private fun run(body: String): Int {
        val code = JavaExceptionMarkers.fold(body.trimIndent(), "// CATCH:", "// END", "// TRY")
        val dir = Files.createTempDirectory("nia-exception-scope")
        try {
            val file = dir.resolve("Example.java")
            Files.writeString(file, "public class Example { static void fail() throws InterruptedException { throw new InterruptedException(); }\n$code\n}")
            assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null, file.toString()), code)
            URLClassLoader(arrayOf(dir.toUri().toURL()), null).use { loader ->
                return loader.loadClass("Example").getMethod("execute").invoke(null) as Int
            }
        } finally { dir.toFile().deleteRecursively() }
    }
    @Test fun earlierLambdaCatchDoesNotOwnTheLaterProtectedCall() {
        assertEquals(3, run("""
            public static int execute() {
                int[] result = {0};
                Runnable r = () -> {
                    try { fail(); } catch (InterruptedException e) { result[0]++; }
                };
                r.run();
                // TRY
                fail();
                // CATCH:java.lang.InterruptedException
                result[0] += 2;
                // END
                return result[0];
            }
        """))
    }
    @Test fun isolatedHandlerIsFoldedInsideTheProtectedLoop() {
        assertEquals(2, run("""
            public static int execute() {
                int count = 0;
                while (count < 2) {
                    // TRY
                    fail();
                }
                // CATCH:java.lang.InterruptedException
                count++;
                // END
                return count;
            }
        """))
    }
}
