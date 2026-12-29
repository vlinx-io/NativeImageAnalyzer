package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.ImplicitDivisionExit
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ImplicitDivisionExitTest {
    private val helper = "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArithmeticException"

    @Test fun nonzeroGuardRetainsTheImplicitException() {
        assertEquals("throw new ArithmeticException(\"/ by zero\");", ImplicitDivisionExit.statement("while(rsi!=0)", helper))
        assertEquals(ImplicitDivisionExit.statement("while(rsi!=0)", helper), ImplicitDivisionExit.statement("while (0 != divisor)", helper))
    }

    @Test fun otherConditionsAndLookalikeHelpersAreNotDivisionExits() {
        assertNull(ImplicitDivisionExit.statement("while(i<bound)", helper))
        assertNull(ImplicitDivisionExit.statement("while(i==0)", helper))
        assertNull(ImplicitDivisionExit.statement("while(i!=0)", "example.ImplicitExceptions.throwNewArithmeticException"))
    }
}
