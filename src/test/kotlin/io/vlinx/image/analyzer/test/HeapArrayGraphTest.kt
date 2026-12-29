package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.HeapArrayGraph
import io.vlinx.image.analyzer.core.HeapArrayGraph.Item.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.nio.file.Path
import java.net.URLClassLoader
import java.io.ByteArrayOutputStream
import javax.tools.ToolProvider
import kotlin.test.*

class HeapArrayGraphTest {
    @TempDir lateinit var directory: Path

    private fun arrays(graph: HeapArrayGraph, extra: String = ""): Class<*> {
        val source = directory.resolve("ArrayFixture.java").toFile()
        source.writeText("public class ArrayFixture { $extra\n${graph.declaration()}\n}")
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        return URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            Class.forName("ArrayFixture\$nia\$ArrayHeap", true, it)
        }
    }

    @Test fun sharedSubarraysAndSelfCyclesSurviveInitialization() {
        val data = mapOf(16L to HeapArrayGraph.Node("java.lang.Object", listOf(Reference(32), Reference(32), Reference(16))),
            32L to HeapArrayGraph.Node("int", listOf(Literal("7"))))
        val graph = HeapArrayGraph(data::get)
        assertNotNull(graph.include(16))
        val root = arrays(graph).getField(graph.name(16)).get(null) as Array<*>
        assertSame(root[0], root[1]); assertSame(root, root[2])
        (root[0] as IntArray)[0] = 29
        assertEquals(29, (root[1] as IntArray)[0])
    }

    @Test fun distinctEqualRowsAndEmptyMultidimensionalArraysRemainDistinct() {
        val data = mapOf(16L to HeapArrayGraph.Node("int[]", listOf(Reference(32), Reference(48))),
            32L to HeapArrayGraph.Node("int", listOf(Literal("5"))),
            48L to HeapArrayGraph.Node("int", listOf(Literal("5"))),
            64L to HeapArrayGraph.Node("int[]", emptyList()))
        val graph = HeapArrayGraph(data::get)
        assertNotNull(graph.include(16)); assertNotNull(graph.include(64))
        val cls = arrays(graph); val root = cls.getField(graph.name(16)).get(null) as Array<*>
        assertNotSame(root[0], root[1])
        assertEquals(0, (cls.getField(graph.name(64)).get(null) as Array<*>).size)
    }

    @Test fun separatelyRequestedRootsReuseSharedRows() {
        val data = mapOf(16L to HeapArrayGraph.Node("int[]", listOf(Reference(48))),
            32L to HeapArrayGraph.Node("int[]", listOf(Reference(48))),
            48L to HeapArrayGraph.Node("int", listOf(Literal("11"))))
        val graph = HeapArrayGraph(data::get)
        assertNotNull(graph.include(16)); assertNotNull(graph.include(32))
        val cls = arrays(graph)
        assertSame((cls.getField(graph.name(16)).get(null) as Array<*>)[0],
            (cls.getField(graph.name(32)).get(null) as Array<*>)[0])
    }

    @Test fun enumLeavesAndNullsKeepTheirRuntimeValues() {
        val graph = HeapArrayGraph { _: Long -> HeapArrayGraph.Node("Kind", listOf(Literal("Kind.B"), Literal("null"), Literal("Kind.B"))) }
        assertNotNull(graph.include(16))
        val root = arrays(graph, "enum Kind { A, B }").getField(graph.name(16)).get(null) as Array<*>
        assertEquals("B", (root[0] as Enum<*>).name); assertNull(root[1]); assertSame(root[0], root[2])
    }

    @Test fun unresolvedGraphIsNotPartiallyPublished() {
        val graph = HeapArrayGraph { offset -> when (offset) {
            16L -> HeapArrayGraph.Node("java.lang.Object", listOf(Reference(32)))
            48L -> HeapArrayGraph.Node("int", listOf(Literal("3")))
            else -> null
        } }
        assertNotNull(graph.include(48))
        val before = graph.declaration()
        assertNull(graph.include(16))
        assertEquals(before, graph.declaration())
    }
}
