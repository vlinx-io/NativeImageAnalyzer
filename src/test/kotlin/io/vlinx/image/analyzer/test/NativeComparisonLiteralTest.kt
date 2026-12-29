package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeComparisonLiteral
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class NativeComparisonLiteralTest {
    @Test fun decimalThresholdsKeepTheirSignedCmp32Meaning() {
        for (threshold in listOf(-9, -99, -999, -9999, Int.MIN_VALUE, Int.MAX_VALUE)) {
            val encoded = threshold.toLong() and 0xffffffffL
            for (branch in listOf("jl", "jge", "je", "jne")) {
                val restored = NativeComparisonLiteral.signed(branch, "dword ptr [rsp + 8]", encoded)
                assertEquals(threshold.toLong(), (restored as Number).toLong())
            }
        }
    }

    @Test fun positiveLiteralProvenanceIsNotReformatted() {
        assertEquals("0x2edad", NativeComparisonLiteral.signed("je", "eax", "0x2edad"))
        assertEquals(23L, NativeComparisonLiteral.signed("jl", "eax", 23L))
        assertEquals(-1, NativeComparisonLiteral.signed("je", "eax", "0xffffffff"))
    }

    @Test fun unsignedWiderAndNonconstantOperandsRemainSeparate() {
        assertEquals(4294967295L, NativeComparisonLiteral.signed("ja", "eax", 4294967295L))
        assertEquals(4294967295L, NativeComparisonLiteral.signed("jg", "rax", 4294967295L))
        assertEquals(65535L, NativeComparisonLiteral.signed("jg", "ax", 65535L))
        assertEquals("value", NativeComparisonLiteral.signed("jg", "eax", "value"))
    }
}
