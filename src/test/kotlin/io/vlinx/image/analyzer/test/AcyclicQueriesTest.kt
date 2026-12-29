package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.AcyclicQueries
import org.junit.jupiter.api.Test
import kotlin.test.*

class AcyclicQueriesTest {
    @Test fun sharedDiamondGraphDoesNotExpandExponentially() {
        val queries = AcyclicQueries<Int, String>("?")
        var visits = 0
        fun infer(n: Int): String = queries.resolve(n, false) {
            visits++
            if (n == 0) "long" else {
                val a = infer(n - 1); val b = infer(n - 1)
                if (a == b) a else "?"
            }
        }
        assertEquals("long", infer(36))
        assertEquals(37, visits)
    }

    @Test fun cyclicPartialResultIsRecomputedOnAnotherPath() {
        val q = AcyclicQueries<String, String>("?")
        fun infer(key: String): String = q.resolve(key, false) {
            val other = infer(if (key == "a") "b" else "a")
            val own = if (key == "a") "int" else "Object"
            if (other == "?") own else if (other == own) own else "conflict"
        }
        q.resolve("root", false) {
            assertEquals("conflict", infer("a"))
            assertEquals("conflict", infer("b"))
            "ok"
        }
        assertTrue(q.cycleHits > 0)
    }

    @Test fun modesAndLaterRootQueriesDoNotShareTypeResults() {
        val q = AcyclicQueries<String, String>("?")
        q.resolve("root", false) {
            assertEquals("int", q.resolve("value", false) { "int" })
            assertEquals("long", q.resolve("value", true) { "long" })
            "ok"
        }
        assertEquals("Object", q.resolve("value", false) { "Object" })
    }

    @Test fun unknownExternalCyclesAndFailuresAreNotMemoized() {
        val q = AcyclicQueries<String, String>("?")
        q.resolve("root", false) {
            assertEquals("?", q.resolve("value", false) { "?" })
            assertEquals("int", q.resolve("value", false) { "int" })
            assertEquals("int", q.resolve("guarded", false) { q.cycle(); "int" })
            assertEquals("Object", q.resolve("guarded", false) { "Object" })
            assertFailsWith<IllegalStateException> { q.resolve("failed", false) { error("failure") } }
            assertEquals("long", q.resolve("failed", false) { "long" })
            "ok"
        }
        assertEquals(0, q.depth)
    }
}
