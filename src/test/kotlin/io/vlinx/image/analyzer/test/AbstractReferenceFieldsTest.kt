package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.AbstractReferenceFields
import org.junit.jupiter.api.Test
import kotlin.test.*

class AbstractReferenceFieldsTest {
    @Test fun aWitnessedReferenceMustFitEveryConcreteLayout() {
        assertTrue(AbstractReferenceFields.bounded(true, false, 4, 4, listOf(16, 24)))
        assertTrue(AbstractReferenceFields.bounded(true, false, 12, 4, listOf(16, 24)))
        assertFalse(AbstractReferenceFields.bounded(true, false, 12, 4, listOf(8, 24)))
        assertFalse(AbstractReferenceFields.bounded(true, false, 16, 4, listOf(16, 24)))
    }
    @Test fun missingLayoutsHeadersWidthsAndInterfacesAreNotAccepted() {
        assertFalse(AbstractReferenceFields.bounded(true, false, 4, 4, emptyList()))
        assertFalse(AbstractReferenceFields.bounded(false, false, 4, 4, listOf(16)))
        assertFalse(AbstractReferenceFields.bounded(true, true, 4, 4, listOf(16)))
        for (offset in listOf(-4L, 0L, 1L, 6L, Long.MAX_VALUE))
            assertFalse(AbstractReferenceFields.bounded(true, false, offset, 4, listOf(16)))
        for (width in listOf(1, 2, 8))
            assertFalse(AbstractReferenceFields.bounded(true, false, 4, width, listOf(16)))
    }
}
