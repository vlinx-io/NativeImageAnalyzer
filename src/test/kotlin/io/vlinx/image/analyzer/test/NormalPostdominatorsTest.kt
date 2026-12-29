package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NormalPostdominators
import org.junit.jupiter.api.Test
import kotlin.test.*

class NormalPostdominatorsTest {
    @Test fun sharedDefaultIsNotTheContinuationOfTheWholeDispatch() {
        val post = NormalPostdominators(mapOf(0 to setOf(1, 2), 1 to setOf(3, 4), 2 to setOf(3, 5),
            3 to setOf(6), 4 to setOf(6), 5 to setOf(6), 6 to emptySet()), setOf(6))
        assertFalse(3 in post.sets.getValue(0))
        assertEquals(6, post.immediate(0))
    }
    @Test fun earlyNormalReturnMustNotBeSkippedButThrowOnlyPathsHaveNoContinuation() {
        val edges = mapOf(0 to setOf(1, 2), 1 to emptySet(), 2 to setOf(3), 3 to emptySet())
        assertNull(NormalPostdominators(edges, setOf(1, 3)).immediate(0))
        assertEquals(2, NormalPostdominators(edges, setOf(3)).immediate(0))
    }
}
