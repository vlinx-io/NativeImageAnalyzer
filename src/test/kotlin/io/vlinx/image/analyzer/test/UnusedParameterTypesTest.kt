package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.Signatures
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals

class UnusedParameterTypesTest {
    @Test fun primitiveAbiPreservesLocationsWithoutInventingTheKindOfUnusedSlots() {
        assertEquals("java.lang.Object", Signatures.nativeParameterType("long", true, null, true))
        assertEquals("api.Loader", Signatures.nativeParameterType("long", true, "api.Loader", false))
        assertEquals("?", Signatures.nativeParameterType("long", true, "long", true))
        assertEquals("long", Signatures.nativeParameterType("long", false, null, true))
        assertEquals("long", Signatures.nativeParameterType("long", true, null, false))
        assertEquals("int", Signatures.nativeParameterType("int", true, "int", false))
    }

    @Test fun nullEvidenceOnlyTypesAnUnusedSlotAndPreservesConcreteReferences() {
        assertEquals("java.lang.Object", Signatures.constructorParamType("?u", null, true))
        assertEquals("api.Loader", Signatures.constructorParamType("?u", "api.Loader", true))
        assertEquals("java.lang.Class[]", Signatures.constructorParamType("?u", "java.lang.Class[]", true))
        assertEquals("int", Signatures.constructorParamType("?u", null, false))
    }

    @Test fun usedUnknownReferencesAndContradictoryScalarEvidenceAreNotGuessed() {
        assertEquals("?", Signatures.constructorParamType("?", null, true))
        assertEquals("?", Signatures.constructorParamType("long?", null, true))
        for (type in listOf("int", "long", "double", "boolean"))
            assertEquals("?", Signatures.constructorParamType("?u", type, true))
    }
    @Test fun gcObjectRootProvesOnlyReferenceKindAndKeepsConcreteEvidence() {
        assertEquals("java.lang.Object", Signatures.constructorParamType("long?", null, false, true))
        assertEquals("java.lang.Object", Signatures.constructorParamType("?", null, true, true))
        assertEquals("api.Loader", Signatures.constructorParamType("long?", "api.Loader", true, true))
        assertEquals("?", Signatures.constructorParamType("long?", "long", false, true))
        assertEquals("?", Signatures.constructorParamType("int", null, false, true))
    }
}
