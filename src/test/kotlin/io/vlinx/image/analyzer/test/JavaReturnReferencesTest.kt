package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaReturnReferences
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class JavaReturnReferencesTest {
    @Test fun allRegionsUseTheCapturedIdentityWithoutChangingQuotedTextOrOtherCalls() {
        val code = "int[][] matrix = new int[2][3]; if (ret_4[0] != null) { while (i < ret_4[0].length) { ret_4[0][i++] = ret_40; } } System.out.println(\"ret_4\");"
        val expected = "int[][] matrix = new int[2][3]; if (matrix[0] != null) { while (i < matrix[0].length) { matrix[0][i++] = ret_40; } } System.out.println(\"ret_4\");"
        assertEquals(expected, JavaReturnReferences.bind(code, mapOf("ret_4" to "matrix")))
    }
}
