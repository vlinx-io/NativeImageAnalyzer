package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.StaticFields
import org.junit.jupiter.api.Test
import kotlin.test.*

class StaticFieldLocationsTest {
    @Test fun repeatedAndOverlappingMissesDoNotRepeatHeapProbes() {
        val probes = HashMap<Long, Int>()
        val locations = StaticFields.Locations({ at ->
            probes[at] = (probes[at] ?: 0) + 1
            null
        }, { error("Not an array") })
        repeat(20) {
            assertNull(locations.locate(128, 4))
            assertNull(locations.locate(120, 8))
        }
        assertEquals((8L..128L step 8).toSet(), probes.keys)
        assertTrue(probes.values.all { it == 1 })
    }

    @Test fun wideAccessCanConfirmAnEarlierByteMissAtTheSameOffset() {
        val locations = StaticFields.Locations({ if (it == 32L) "[B" else null }, { 64 })
        assertNull(locations.locate(48, 1))
        assertEquals(StaticFields.Kind.PRIMITIVE, locations.locate(48, 4)?.kind)
        assertEquals(StaticFields.Kind.PRIMITIVE, locations.locate(48, 1)?.kind)
    }

    @Test fun confirmationAtAnotherOffsetOverridesCachedByteMisses() {
        val locations = StaticFields.Locations({ if (it == 32L) "[B" else null }, { 64 })
        assertNull(locations.locate(48, 1))
        assertNull(locations.locate(56, 1))
        assertNotNull(locations.locate(64, 8))
        assertNotNull(locations.locate(48, 1))
        assertNotNull(locations.locate(56, 1))
        assertNull(locations.locate(104, 1)) // Exclusive end of the array data.
    }

    @Test fun anArrayThatDoesNotCoverOneQueryRemainsEligibleForAnother() {
        val locations = StaticFields.Locations({ if (it == 32L) "[Ljava.lang.Object;" else null }, { 8 })
        assertNull(locations.locate(80, 4))
        assertEquals(StaticFields.Kind.OBJECT, locations.locate(48, 4)?.kind)
        assertNull(locations.locate(72, 4))
    }

    @Test fun otherArrayHubsAreNotStaticFieldStorage() {
        val locations = StaticFields.Locations({ if (it == 32L) "[I" else null }, { 64 })
        assertNull(locations.locate(48, 4))
        assertNull(locations.locate(48, 8))
    }
}
