package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import java.io.ByteArrayOutputStream
import java.net.URLClassLoader
import java.nio.file.Path
import javax.tools.ToolProvider
import kotlin.test.*

class MonitorRegionsTest {
    private data class Node(val body: List<JStmt>, val term: Structurer.Term)
    private fun go(to: Long) = Structurer.Term.Goto(to)
    private fun ret(value: String) = Structurer.Term.Exit(listOf(JStmt.Return(value)))
    private fun enter(site: Long, lock: String = "lock") = JStmt.Monitor(true, site, lock)
    private fun exit(site: Long, lock: String = "lock") = JStmt.Monitor(false, site, lock)
    private fun check(expression: String) = JStmt.Eval("check($expression)")
    private fun render(nodes: Map<Long, Node>, same: (Long, Long) -> Boolean = { _, _ -> true },
                       copies: Map<Pair<Long, Long>, List<JStmt>> = emptyMap()): String {
        val emitter = object : Structurer.Emitter {
            override fun body(node: Long) = nodes.getValue(node).body
            override fun terminator(node: Long) = nodes.getValue(node).term
            override fun edge(from: Long, to: Long) = copies[from to to].orEmpty()
        }
        return JavaPrinter.print(MonitorRegions.structure(0, nodes.keys, emitter, same), 2)
    }
    @TempDir lateinit var directory: Path
    private fun execute(body: String, extra: String = "", invoke: String = "run(0)"): Any? {
        val file = directory.resolve("MonitorFixture.java").toFile()
        file.writeText("""
            public class MonitorFixture {
                static final Object lock = new Object(), other = new Object();
                static int count;
                static void check(boolean b) { if (!b) throw new AssertionError(); }
                static int run(int path) {
                    int value = 0;
                    $body
                }
                $extra
                public static Object test() throws Exception { return $invoke; }
            }
        """.trimIndent())
        val errors = ByteArrayOutputStream()
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, errors, "-proc:none", "-d", directory.toString(), file.toString()), errors.toString())
        return URLClassLoader(arrayOf(directory.toUri().toURL()), javaClass.classLoader).use {
            it.loadClass("MonitorFixture").getMethod("test").invoke(null)
        }
    }

    @Test fun multipleExitsReleaseBeforeOutsideCodeAndKeepPhiCopies() {
        val body = render(linkedMapOf(
            0L to Node(listOf(check("!Thread.holdsLock(lock)"), enter(1), check("Thread.holdsLock(lock)")), Structurer.Term.Cond("path == 0", 10, 20)),
            10L to Node(listOf(JStmt.Assign("value", "31"), exit(2), check("!Thread.holdsLock(lock)")), go(30)),
            20L to Node(listOf(JStmt.Assign("value", "47"), exit(3), check("!Thread.holdsLock(lock)")), go(30)),
            30L to Node(listOf(check("!Thread.holdsLock(lock)")), ret("value"))
        ), copies = mapOf((10L to 30L) to listOf(JStmt.Assign("value", "value + 2")),
            (20L to 30L) to listOf(JStmt.Assign("value", "value + 5"))))
        assertEquals(85, execute(body, invoke = "run(0) + run(1)"))
    }

    @Test fun nestedAndReentrantMonitorsRetainTheirIndividualScopes() {
        for (second in listOf("other", "lock")) {
            val body = render(linkedMapOf(0L to Node(listOf(
                enter(1), check("Thread.holdsLock(lock)"), enter(2, second),
                check("Thread.holdsLock($second)"), exit(3, second),
                check("Thread.holdsLock(lock)"), check(if (second == "other") "!Thread.holdsLock(other)" else "true"),
                exit(4), check("!Thread.holdsLock(lock)")), ret("17"))),
                same = { a, b -> (a == 1L && b == 4L) || (a == 2L && b == 3L) })
            assertEquals(17, execute(body))
        }
    }

    @Test fun loopAcquisitionAndReleaseStayInsideEachIteration() {
        val body = render(linkedMapOf(
            0L to Node(emptyList(), go(10)),
            10L to Node(listOf(enter(1), check("Thread.holdsLock(lock)"), JStmt.Assign("value", "value + 1"), exit(2), check("!Thread.holdsLock(lock)")),
                Structurer.Term.Cond("value < 4", 10, 20)),
            20L to Node(emptyList(), ret("value"))))
        assertEquals(4, execute(body))
    }

    @Test fun exceptionsReleaseTheMonitorAndContentionKeepsUpdatesAtomic() {
        val body = render(linkedMapOf(0L to Node(listOf(enter(1), check("Thread.holdsLock(lock)"),
            JStmt.Eval("failIf(path == 1)"), JStmt.Assign("count", "count + 1"), exit(2)), ret("0"))))
        val extra = """
            static void failIf(boolean b) { if (b) throw new IllegalArgumentException(); }
            static boolean exercise() throws Exception {
                try { run(1); throw new AssertionError(); } catch (IllegalArgumentException expected) {}
                check(!Thread.holdsLock(lock));
                Thread[] threads = new Thread[3];
                for (int i = 0; i < threads.length; i++) {
                    threads[i] = new Thread(() -> { for (int j = 0; j < 2000; j++) run(0); });
                    threads[i].setDaemon(true); threads[i].start();
                }
                for (Thread t : threads) { t.join(5000); check(!t.isAlive()); }
                return count == 6000;
            }
        """.trimIndent()
        assertEquals(true, execute(body, extra, "exercise()"))
    }

    @Test fun unbalancedOrUnprovedLockStacksAreRejected() {
        assertFailsWith<CorePipeline.Unsupported> { render(mapOf(0L to Node(listOf(exit(2)), ret("0")))) }
        assertFailsWith<CorePipeline.Unsupported> { render(mapOf(0L to Node(listOf(enter(1)), ret("0")))) }
        assertFailsWith<CorePipeline.Unsupported> { render(mapOf(0L to Node(listOf(enter(1), exit(2)), ret("0"))), { _, _ -> false }) }
        assertFailsWith<CorePipeline.Unsupported> { render(linkedMapOf(
            0L to Node(emptyList(), Structurer.Term.Cond("path == 0", 10, 20)),
            10L to Node(listOf(enter(1)), go(20)),
            20L to Node(emptyList(), ret("0")))) }
    }
}
