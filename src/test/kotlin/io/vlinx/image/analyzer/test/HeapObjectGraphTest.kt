package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.HeapObjectGraph
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.nio.file.Path
import java.net.URLClassLoader
import java.io.ByteArrayOutputStream
import javax.tools.ToolProvider
import kotlin.test.*

class HeapObjectGraphTest {
    @TempDir lateinit var directory: Path

    private fun objects(nodes: Map<Long, HeapObjectGraph.Node>): Class<*> {
        val source = directory.resolve("ObjectFixture.java").toFile()
        source.writeText("public class ObjectFixture { public static class Cell { public Cell f_4, f_8; public long f_10; }\n" +
            HeapObjectGraph.declaration(nodes) + "\n}")
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        return URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            Class.forName("ObjectFixture\$nia\$ObjectHeap", true, it)
        }
    }

    @Test fun selfAndMutualLinksAreAssignedAfterBothObjectsExist() {
        val cls = objects(linkedMapOf(
            16L to HeapObjectGraph.Node("Cell", linkedMapOf(4L to "o_20", 8L to "o_10", 16L to "7L")),
            32L to HeapObjectGraph.Node("Cell", linkedMapOf(4L to "o_10", 8L to "o_10", 16L to "9L"))))
        val a = cls.getField("o_10").get(null); val b = cls.getField("o_20").get(null)
        assertSame(b, a.javaClass.getField("f_4").get(a))
        assertSame(a, b.javaClass.getField("f_4").get(b))
        assertSame(a, a.javaClass.getField("f_8").get(a))
        assertEquals(9L, b.javaClass.getField("f_10").getLong(b))
    }

    @Test fun sharedReferencesAndEqualDistinctObjectsKeepTheirIdentities() {
        val cls = objects(linkedMapOf(
            16L to HeapObjectGraph.Node("Cell", mapOf(4L to "o_30", 8L to "o_30")),
            32L to HeapObjectGraph.Node("Cell", mapOf(4L to "o_30", 8L to "null")),
            48L to HeapObjectGraph.Node("Cell", mapOf(16L to "11L")),
            64L to HeapObjectGraph.Node("Cell", mapOf(16L to "11L"))))
        val a = cls.getField("o_10").get(null); val b = cls.getField("o_20").get(null)
        val shared = a.javaClass.getField("f_4").get(a)
        assertSame(shared, a.javaClass.getField("f_8").get(a))
        assertSame(shared, b.javaClass.getField("f_4").get(b))
        assertNotSame(shared, cls.getField("o_40").get(null))
        shared.javaClass.getField("f_10").setLong(shared, 29L)
        assertEquals(29L, shared.javaClass.getField("f_10").getLong(b.javaClass.getField("f_4").get(b)))
        assertNull(b.javaClass.getField("f_8").get(b))
    }
}
