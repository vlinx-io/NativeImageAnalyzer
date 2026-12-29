package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.PlatformModuleOwners
import io.vlinx.image.analyzer.core.PlatformModuleOwners.Member
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PlatformModuleOwnersTest {
    @Test fun ordinaryPlatformClassesAnchorTheirGeneratedMembers() {
        assertEquals(setOf(11L), PlatformModuleOwners.infer(listOf(
            Member(11, false, true), Member(11, false, true), Member(11, true, false))))
    }

    @Test fun syntheticClassesCannotEstablishTheirOwnPlatformOwnership() {
        assertTrue(PlatformModuleOwners.infer(listOf(Member(11, true, true), Member(22, true, false))).isEmpty())
    }

    @Test fun anOrdinaryUnknownOrPatchedClassMakesTheModuleAmbiguous() {
        assertTrue(PlatformModuleOwners.infer(listOf(
            Member(11, false, true), Member(11, false, false), Member(11, true, false))).isEmpty())
    }

    @Test fun applicationAndMissingModuleIdentitiesDoNotBorrowOtherAnchors() {
        assertEquals(setOf(11L), PlatformModuleOwners.infer(listOf(
            Member(11, false, true), Member(22, false, false), Member(22, true, false),
            Member(0, false, true), Member(0, true, false))))
    }
}
