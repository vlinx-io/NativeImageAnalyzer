package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.VirtualDeclarations
import org.junit.jupiter.api.Test
import kotlin.test.*

class VirtualDeclarationsTest {
    @Test fun refinedSignatureReplacesEarlierInferenceForTheSameSlot() {
        val declarations = VirtualDeclarations()
        assertTrue(declarations.record("Contract", 96, "int apply(int[] value);"))
        assertTrue(declarations.record("Contract", 96, "int apply(Context value);"))
        assertEquals(setOf("int apply(Context value);"), declarations.forOwner("Contract"))
        assertFalse(declarations.record("Contract", 96, "int apply(Context value);"))
    }

    @Test fun distinctSlotsPreserveRealOverloads() {
        val declarations = VirtualDeclarations()
        declarations.record("Contract", 96, "int apply(int[] value);")
        declarations.record("Contract", 104, "int apply(Context value);")
        assertEquals(setOf("int apply(int[] value);", "int apply(Context value);"), declarations.forOwner("Contract"))
    }

    @Test fun sameOffsetInAnotherReceiverTypeIsIndependent() {
        val declarations = VirtualDeclarations()
        declarations.record("First", 96, "int apply(int value);")
        declarations.record("Second", 96, "long apply(long value);")
        assertEquals(setOf("int apply(int value);"), declarations.forOwner("First"))
        assertEquals(setOf("long apply(long value);"), declarations.forOwner("Second"))
        assertEquals(emptySet(), declarations.forOwner("Unknown"))
    }
}
