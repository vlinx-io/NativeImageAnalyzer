package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ConstructorDeclarations
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstructorDeclarationsTest {
    @Test fun promotionInvalidatesEarlierSimplificationEvenIfFullAnalysisFails() {
        val declarations = ConstructorDeclarations()
        assertTrue(declarations.record("Owner", 1, "simplified", false))
        assertTrue(declarations.requireFull("Owner", 1))
        assertNull(declarations.get("Owner", 1))
        assertFalse(declarations.record("Owner", 1, "simplified", false))
        assertTrue(declarations.forOwner("Owner").isEmpty())
    }

    @Test fun fullBodyIsNotReplacedByRepeatedSimpleInference() {
        val declarations = ConstructorDeclarations()
        declarations.requireFull("Owner", 1)
        assertTrue(declarations.record("Owner", 1, "full", true))
        repeat(3) {
            assertFalse(declarations.record("Owner", 1, "simplified", false))
            assertFalse(declarations.record("Owner", 1, "full", true))
            assertFalse(declarations.requireFull("Owner", 1))
            assertEquals("full", declarations.get("Owner", 1))
        }
        assertTrue(declarations.record("Owner", 1, "refined full", true))
    }

    @Test fun independentConstructorsRetainTheirOwnAnalysisMode() {
        val declarations = ConstructorDeclarations()
        declarations.requireFull("Owner", 1)
        assertTrue(declarations.record("Owner", 2, "other constructor", false))
        assertTrue(declarations.record("Other", 1, "other owner", false))
        assertEquals(setOf("other constructor"), declarations.forOwner("Owner"))
        assertEquals(setOf("other owner"), declarations.forOwner("Other"))
    }

    @Test fun successfulProvisionalAnalysisProtectsItsBodyWithoutEarlierRequirement() {
        val declarations = ConstructorDeclarations()
        assertTrue(declarations.record("Owner", 1, "simplified", false))
        assertTrue(declarations.record("Owner", 1, "full", true))
        assertFalse(declarations.record("Owner", 1, "simplified", false))
        // A later structural requirement must not invalidate the already
        // recovered full body merely because discovery started provisionally.
        assertFalse(declarations.requireFull("Owner", 1))
        assertEquals(setOf("full"), declarations.forOwner("Owner"))
    }

    @Test fun accessModifierInsertsAfterLeadingAnnotations() {
        val declarations = ConstructorDeclarations()
        val annotated = "@org.example.Mark\nOwner(int a) {\n}"
        declarations.record("pkg.Owner", 1, annotated, true, listOf("int"))
        val emitted = declarations.forOwner("pkg.Owner") { "public " }.single()
        assertEquals("@org.example.Mark\npublic Owner(int a) {\n}", emitted)
    }
}
