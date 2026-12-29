package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.EnumImageInitialization
import io.vlinx.image.analyzer.core.HeapArrayGraph
import io.vlinx.image.analyzer.core.HeapArrayGraph.Item.Literal
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class EnumImageInitializationTest {
    @TempDir lateinit var directory: Path

    private fun run(first: String, mutate: Boolean = false) {
        val graph = HeapArrayGraph { offset -> when (offset) {
            16L, 32L -> HeapArrayGraph.Node("Kind", listOf(Literal("Kind.A"), Literal("Kind.B")))
            48L -> HeapArrayGraph.Node("Other", listOf(Literal("Other.X")))
            else -> null
        } }
        for (offset in listOf(16L, 32L, 48L)) assertNotNull(graph.include(offset))
        val own = linkedMapOf("own" to "nia\$ArrayHeap.a_20", "stamp" to "19L")
        fun common(code: Int) = linkedMapOf("deps" to "nia\$ArrayHeap.a_10", "peers" to "nia\$ArrayHeap.a_30", "code" to "$code")
        val kind = EnumImageInitialization.members(listOf(
            EnumImageInitialization.Constant("A", common(7), own),
            EnumImageInitialization.Constant("B", common(11)))).joinToString("\n")
        val other = EnumImageInitialization.members(listOf(
            EnumImageInitialization.Constant("X", mapOf("refs" to "nia\$ArrayHeap.a_10")))).joinToString("\n")
        val source = directory.resolve("EnumFixture.java").toFile()
        source.writeText("""
            public class EnumFixture {
                enum Kind {
                    A {
                        Kind[] own; long stamp;
                        Kind[] own() { return own; }
                        long stamp() { return stamp; }
                        ${EnumImageInitialization.ownInitializer(own)}
                    }, B;
                    Kind[] deps; Other[] peers; int code;
                    Kind[] own() { return null; }
                    long stamp() { return 0; }
                    $kind
                }
                enum Other { X; Kind[] refs; $other }
                ${graph.declaration()}
                public static boolean check() {
                    return Kind.A.deps[0] == Kind.A && Kind.A.deps[1] == Kind.B
                        && Kind.A.deps == Kind.B.deps && Kind.A.peers[0] == Other.X
                        && Other.X.refs == Kind.A.deps && Kind.A.own()[0] == Kind.A
                        && Kind.A.own() != Kind.A.deps && Kind.A.stamp() == 19L
                        && Kind.A.code == 7 && Kind.B.code == 11;
                }
                public static boolean mutate() {
                    Kind.A.own()[0] = Kind.B;
                    Kind.A.deps[1] = Kind.A;
                    Kind.B.code = 29;
                    return Kind.A.deps[0] == Kind.A && Kind.A.own()[0] == Kind.B
                        && Other.X.refs[1] == Kind.A && Kind.B.deps[1] == Kind.A
                        && Kind.A.code == 7 && Kind.B.code == 29;
                }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors,
            "-proc:none", "-d", directory.toString(), source.toString()), errors.toString())
        URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use { loader ->
            Class.forName("EnumFixture\$$first", true, loader)
            val fixture = Class.forName("EnumFixture", true, loader)
            assertEquals(true, fixture.getMethod("check").invoke(null))
            if (mutate) assertEquals(true, fixture.getMethod("mutate").invoke(null))
        }
    }

    @Test fun enumFirstInitializationPublishesEveryConstantBeforeArrayBackReferences() = run("Kind")
    @Test fun arrayHolderFirstInitializationKeepsTheSameObjectGraph() = run("nia\$ArrayHeap")
    @Test fun otherEnumFirstInitializationPreservesCrossEnumCycles() = run("Other")
    @Test fun sharedAndDistinctArraysAndAnonymousFieldsRemainMutable() = run("Kind", true)
}
