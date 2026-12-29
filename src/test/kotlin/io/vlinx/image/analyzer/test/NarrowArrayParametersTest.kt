package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.Signatures
import org.junit.jupiter.api.Test
import kotlin.test.*

class NarrowArrayParametersTest {
    @Test fun byteLoadsCanBelongToBooleanArrays() {
        assertTrue(Signatures.observedArrayStorage("byte[]", setOf("boolean[]")))
        assertEquals("boolean[]", Signatures.constructorParamType("byte[]", "boolean[]"))
        assertEquals("byte[]", Signatures.constructorParamType("byte[]", "byte[]"))
    }

    @Test fun unsignedShortReadsDoNotProveCharStorage() {
        assertTrue(Signatures.observedArrayStorage("char[]", setOf("short[]")))
        assertEquals("short[]", Signatures.constructorParamType("char[]", "short[]"))
        assertEquals("char[]", Signatures.constructorParamType("short[]", "char[]"))
    }

    @Test fun missingOrConflictingFactsDoNotResolveStorage() {
        for (observed in listOf(emptySet(), setOf("byte[]", "boolean[]"), setOf("?"), setOf("Object"), setOf("null")))
            assertFalse(Signatures.observedArrayStorage("byte[]", observed))
        assertEquals("byte[]", Signatures.constructorParamType("byte[]", null))
    }

    @Test fun incompatibleWidthsAndPositiveFloatingEvidenceRemainDistinct() {
        for ((raw, observed) in listOf("byte[]" to "short[]", "char[]" to "byte[]", "float[]" to "int[]", "double[]" to "long[]", "long[]" to "float[]", "int[]" to "double[]", "byte[]" to "boolean[][]")) {
            assertFalse(Signatures.observedArrayStorage(raw, setOf(observed)))
            assertEquals(raw, Signatures.constructorParamType(raw, observed))
        }
    }

    @Test fun integerWidthCopiesDoNotOverrideKnownFloatingArrayStorage() {
        for ((raw, actual) in listOf("int[]" to "float[]", "long[]" to "double[]")) {
            assertTrue(Signatures.observedArrayStorage(raw, setOf(actual)))
            assertEquals(actual, Signatures.constructorParamType(raw, actual))
            assertFalse(Signatures.observedArrayStorage(raw, setOf(raw, actual)))
            assertFalse(Signatures.observedArrayStorage(raw, emptySet()))
        }
    }

}
