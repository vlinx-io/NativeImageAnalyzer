package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.BooleanReturnComparison
import io.vlinx.image.analyzer.codegen.PlatformReturnType
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ReturnCaptureTest {
    @Test fun platformResultUsesExactOwnerAndBridgeContract() {
        assertEquals("String", PlatformReturnType.of("java.util.Scanner.next"))
        assertEquals("String", PlatformReturnType.of("java.util.Scanner.nextLine"))
        assertEquals("boolean", PlatformReturnType.of("java.lang.String.equalsIgnoreCase"))
        assertEquals("void", PlatformReturnType.of("java.util.Scanner.close"))
        assertEquals("void", PlatformReturnType.of("java.io.PrintStream.newLine"))
        assertNull(PlatformReturnType.of("example.Scanner.next"))
        assertNull(PlatformReturnType.of("example.String.equalsIgnoreCase"))
    }

    @Test fun conflictingOverloadResultsRemainUnknown() {
        assertNull(PlatformReturnType.of("java.lang.Math.abs"))
        assertNull(PlatformReturnType.of("java.util.Scanner.missingMethod"))
    }

    @Test fun booleanZeroTestsUseBothOperandOrders() {
        val names = setOf("var132", "var134")
        assertEquals("(!var132 || var134)", BooleanReturnComparison.normalize("(var132 == 0 || 0 != var134)", names))
        assertEquals("var132 && !var134", BooleanReturnComparison.normalize("var132!=0 && 0==var134", names))
    }

    @Test fun unknownValuesAndNumericTokensArePreserved() {
        val expression = "var132==0 || var134==01 || var134==0.5 || obj.var134==0 || var134extra==0"
        assertEquals(expression, BooleanReturnComparison.normalize(expression, setOf("var134")))
    }

    @Test fun zeroInsideAnArithmeticOperandIsNotABooleanTest() {
        val expression = "var134==0 + 1 || x + 0 == var134 || var134==0/2"
        assertEquals(expression, BooleanReturnComparison.normalize(expression, setOf("var134")))
    }

    @Test fun quotedTextAndEscapedQuotesArePreserved() {
        val expression = "check(\"var134==0 \\\" 0!=var134\", '0') || var134==0"
        assertEquals("check(\"var134==0 \\\" 0!=var134\", '0') || !var134", BooleanReturnComparison.normalize(expression, setOf("var134")))
    }
}
