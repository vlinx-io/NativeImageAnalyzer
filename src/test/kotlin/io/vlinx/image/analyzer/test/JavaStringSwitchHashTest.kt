package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaStringSwitchHash
import org.junit.jupiter.api.Test
import kotlin.test.*

class JavaStringSwitchHashTest {
    @Test fun unusedCaptureIsRedundantOnlyBeforeTheSameStringSwitch() {
        val body = "    switch (text) {\n        case \"label\": println(\"different output\"); break;\n    }"
        assertEquals(body, JavaStringSwitchHash.removeRedundantCapture("    int hash = text.hashCode();\n" + body))
        for (tail in listOf(body.replace("text)", "other)"), "    effect();\n" + body, body + "\n    println(hash);")) {
            val code = "    int hash = text.hashCode();\n" + tail
            assertEquals(code, JavaStringSwitchHash.removeRedundantCapture(code))
        }
    }
    @Test fun usedHashMustNotDisappearFromOrdinaryIntegerDispatch() {
        val code = "int hash = text.hashCode();\nif (hash == 3) { println(\"x\"); }"
        assertEquals(code, JavaStringSwitchHash.removeRedundantCapture(code))
    }
}
