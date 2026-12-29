package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaCallFolding
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class JavaCallFoldingTest {
    private fun fold(vararg lines: String) = JavaCallFolding.fold(lines.map { "    $it" }, "<dead>").map(String::trim)

    @Test fun adjacentCaptureCanBeFolded() {
        assertEquals(listOf("consume(parse(input));"), fold("int ret0 = parse(input);", "consume(ret0);"))
    }

    @Test fun parsingExceptionsKeepTheirOrder() {
        val lines = arrayOf("int ret0 = parse(first);", "int second = parse(other);", "consume(ret0, second);")
        assertEquals(lines.toList(), fold(*lines))
    }

    @Test fun clockAndMutationCannotBeCrossed() {
        for (effect in listOf("long stamp = clock();", "input = other;", "counter++;", "values[0] = 1;")) {
            val lines = arrayOf("int ret0 = read(input);", effect, "consume(ret0);")
            assertEquals(lines.toList(), fold(*lines))
        }
    }

    @Test fun conditionalUseDoesNotMoveExecutionIntoBranch() {
        val lines = arrayOf("int ret0 = read(input);", "if (flag) {", "consume(ret0);", "}")
        assertEquals(lines.toList(), fold(*lines))
    }

    @Test fun repeatedUseAndOverwriteKeepTheCapture() {
        val repeated = arrayOf("int ret0 = read(input);", "consume(ret0, ret0);")
        assertEquals(repeated.toList(), fold(*repeated))
        val overwritten = arrayOf("int ret0 = read(input);", "ret0 = other;", "consume(ret0);")
        assertEquals(overwritten.toList(), fold(*overwritten))
    }
}
