package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ClassFilters
import io.vlinx.image.analyzer.Main
import org.junit.jupiter.api.Test
import picocli.CommandLine
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ClassFiltersTest {
    @Test fun defaultSelectionRequiresPositivePlatformEvidenceToExcludeAClass() {
        assertTrue(ClassFilters.include("arbitrary.runtime.Helper", emptyList(), false) { false })
        assertFalse(ClassFilters.include("arbitrary.runtime.Helper", emptyList(), false) { true })
    }

    @Test fun explicitQueriesAndInternalModeDoNotConsultDefaultOwnership() {
        assertTrue(ClassFilters.include("arbitrary.runtime.Helper", listOf("arbitrary.**"), false) { error("default ownership queried") })
        assertTrue(ClassFilters.include("arbitrary.runtime.Helper", emptyList(), true) { error("default ownership queried") })
        assertFalse(ClassFilters.include("arbitrary.runtime.Helper", listOf("other.**"), true) { error("default ownership queried") })
    }

    @Test fun packageMembershipDoesNotDependOnClassCountsOrDepth() {
        assertEquals(listOf("a", "b.service", "c.deep.package", "d.other"), ClassFilters.packages(listOf(
            "a.Entry", "b.service.Single", "c.deep.package.One", "c.deep.package.Two", "d.other.Last", "DefaultClass")))
    }

    @Test fun wildcardsRespectPackageSeparators() {
        for (filter in listOf("a.b.*", "a.b.**")) {
            assertTrue(ClassFilters.matches("a.b.Entry", filter))
            assertTrue(ClassFilters.matches("a.b.child.Entry", filter))
            assertFalse(ClassFilters.matches("a.bc.Entry", filter))
            assertFalse(ClassFilters.matches("a.b", filter))
        }
        assertTrue(ClassFilters.matches("a.b.Entry", "a.b.Entry"))
        assertFalse(ClassFilters.matches("a.b.EntryNested", "a.b.Entry"))
    }

    @Test fun everyScopeSurvivesSelectionAndCliParsing() {
        val main = Main()
        CommandLine(main).parseArgs("binary", "--spring-boot", "--analyze-class", "one.**", "--analyze-class", "two.Service")
        assertEquals(listOf("one.**", "two.Service"), main.analyzeClass)
        assertTrue(ClassFilters.matchesAny("one.Entry", main.analyzeClass))
        assertTrue(ClassFilters.matchesAny("two.Service", main.analyzeClass))
        assertFalse(ClassFilters.matchesAny("two.Other", main.analyzeClass))
    }
}
