package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.splitCallArguments
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class CallArgumentsTest {
    @Test
    fun preservesFormatStringAndFollowingArguments() {
        val format = "\"After year %d, your balance is %,.2f%n\""
        for (brackets in listOf(false, true)) {
            assertEquals(listOf("stream", format, "array", "extra"),
                splitCallArguments("stream, $format, array, extra", brackets).map { it.trim() })
        }
    }

    @Test
    fun ignoresLiteralDelimitersAndEscapedQuotes() {
        val args = listOf(""""a\", ([b], c"""", """"trailing\\"""", "','", "'\\''", "call(1, 2)", "tail")
        for (brackets in listOf(false, true)) {
            assertEquals(args, splitCallArguments(args.joinToString(", "), brackets).map { it.trim() })
        }
    }

    @Test
    fun retainsNestedMemoryOperandsAndJvmArrayDescriptors() {
        val args = listOf("unresolved@[[base, +, 8]]", "Class{[Ljava.lang.Object;}_1", "Class{[I}_2", "tail")
        assertEquals(args, splitCallArguments(args.joinToString(", "), true).map { it.trim() })
        assertEquals(emptyList(), splitCallArguments(""))
    }
}
