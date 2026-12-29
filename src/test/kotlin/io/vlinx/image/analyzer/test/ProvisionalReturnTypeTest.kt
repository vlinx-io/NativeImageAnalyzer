package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.Signatures
import org.junit.jupiter.api.Test
import kotlin.test.*

class ProvisionalReturnTypeTest {
    @Test fun conflictingResiduesRemainUnknownUntilAnActualDiscardIsProved() {
        val residue = setOf("int", "java.lang.Object")
        assertEquals("?", Signatures.provisionalReturnType(residue, false, { error("not a missing result") }, { null }))
        assertEquals("void", Signatures.provisionalReturnType(residue, true,
            { error("discard proof precedes residue inference") }, { error("discarded residues need no join") }))
        // A later consumer invalidates the discard conclusion; no cached void.
        assertEquals("?", Signatures.provisionalReturnType(residue, false, { null }, { null }))
    }

    @Test fun compatibleReferencesAndIndependentReturnEvidenceArePreserved() {
        assertEquals("api.Base", Signatures.provisionalReturnType(setOf("api.Left", "api.Right"), false,
            { null }, { "api.Base" }))
        assertEquals("api.Result", Signatures.provisionalReturnType(emptySet(), false, { "api.Result" }, { null }))
        assertEquals("?", Signatures.provisionalReturnType(emptySet(), false, { null }, { null }))
        assertEquals("int", Signatures.provisionalReturnType(setOf("int"), false, { null }, { null }))
    }
}
