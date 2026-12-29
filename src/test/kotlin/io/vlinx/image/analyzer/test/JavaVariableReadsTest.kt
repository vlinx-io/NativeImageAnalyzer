package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.JavaVariableReads
import org.junit.jupiter.api.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class JavaVariableReadsTest {
    @Test fun arrayDeclarationsDoNotReadTheirOwnTarget() {
        val reads = JavaVariableReads.inLine("Object[][] copy = source;")
        assertFalse("copy" in reads)
        assertTrue("source" in reads)
    }

    @Test fun elementStoresReadTheArrayIndexAndValue() {
        val reads = JavaVariableReads.inLine("rows[i][j] = value;")
        assertTrue(reads.containsAll(setOf("rows", "i", "j", "value")))
    }

    @Test fun arrayAllocationStillReadsItsLength() {
        val reads = JavaVariableReads.inLine("double[] row = new double[length];")
        assertFalse("row" in reads)
        assertTrue("length" in reads)
    }
}
