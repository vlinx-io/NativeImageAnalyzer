package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.NativeRunnableSource
import java.net.URLClassLoader
import java.nio.file.Files
import javax.tools.ToolProvider
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeRunnableSourceTest {
    @Test fun retainedSyntheticMethodDoesNotCollideWithEmittedRunnable() {
        val dir=Files.createTempDirectory("native-runnable")
        try {
            val task=NativeRunnableSource.constructor("task","value++;",true)
            val code="public class Owner { public static int value; void lambda\$main\$0() {} " +
                "public static void main(String[] args) { $task task.run(); } }"
            val source=dir.resolve("Owner.java");Files.writeString(source,code)
            assertEquals(0,ToolProvider.getSystemJavaCompiler().run(null,null,null,"-proc:none","-d",dir.toString(),source.toString()))
            URLClassLoader(arrayOf(dir.toUri().toURL()),null).use { loader ->
                val owner=loader.loadClass("Owner")
                owner.getMethod("main",Array<String>::class.java).invoke(null,emptyArray<String>())
                assertEquals(1,owner.getField("value").getInt(null))
                assertNotNull(owner.getDeclaredMethod("lambda\$main\$0"))
            }
        } finally { dir.toFile().deleteRecursively() }
    }
}
