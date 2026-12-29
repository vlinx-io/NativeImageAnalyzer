package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class CoreStructurerTest {
    /** 用简单的文字 CFG 测结构化：每个结点打印自己的编号 */
    private fun structure(entry: Long, edges: Map<Long, List<Long>>, exits: Set<Long>): String {
        val emitter = object : Structurer.Emitter {
            override fun body(node: Long) = listOf(JStmt.Eval("n$node()"))
            override fun terminator(node: Long): Structurer.Term = when {
                node in exits -> Structurer.Term.Exit(listOf(JStmt.Return(null)))
                edges.getValue(node).size == 2 -> Structurer.Term.Cond("c$node", edges.getValue(node)[0], edges.getValue(node)[1])
                else -> Structurer.Term.Goto(edges.getValue(node)[0])
            }
            override fun edge(from: Long, to: Long) = emptyList<JStmt>()
        }
        return JavaPrinter.print(Structurer(entry, edges, emitter).run(), 0)
    }

    @Test fun diamondBecomesIfWithMerge() {
        val text = structure(1, mapOf(1L to listOf(2L, 3L), 2L to listOf(4L), 3L to listOf(4L), 4L to emptyList()), setOf(4))
        assertTrue(text.contains("if (c1)"), text)
        assertEquals(1, Regex("n4\\(\\)").findAll(text).count(), text)
    }

    @Test fun loopBecomesLabeledLoopWithContinueAndBreak() {
        // 1 -> 2(header) ; 2 -> 3 | 4 ; 3 -> 2 ; 4 exit
        val text = structure(1, mapOf(1L to listOf(2L), 2L to listOf(3L, 4L), 3L to listOf(2L), 4L to emptyList()), setOf(4))
        assertTrue(text.contains("loop2: while (true)"), text)
        assertTrue(text.contains("continue loop2;"), text)
        assertEquals(1, Regex("n4\\(\\)").findAll(text).count(), text)
    }

    @Test fun everyNodeIsEmittedExactlyOnce() {
        // 嵌套循环 + break 到外层之后
        val edges = mapOf(1L to listOf(2L), 2L to listOf(3L, 7L), 3L to listOf(4L), 4L to listOf(5L, 6L),
            5L to listOf(4L, 7L), 6L to listOf(2L), 7L to emptyList())
        val text = structure(1, edges, setOf(7))
        for (n in 1..7) assertEquals(1, Regex("n$n\\(\\)").findAll(text).count(), "n$n in\n$text")
    }

    @Test fun irreducibleGraphIsRejected() {
        val edges = mapOf(1L to listOf(2L, 3L), 2L to listOf(3L), 3L to listOf(2L, 4L), 4L to emptyList())
        assertFailsWith<Structurer.Irreducible> { structure(1, edges, setOf(4)) }
    }
}
