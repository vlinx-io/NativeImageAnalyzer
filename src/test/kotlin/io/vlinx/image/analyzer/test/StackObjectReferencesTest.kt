package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.meta.svm.SVMCodeInfoDecoder
import org.junit.jupiter.api.Test
import kotlin.test.*

class StackObjectReferencesTest {
    private val decoder = SVMCodeInfoDecoder(byteArrayOf(), byteArrayOf(), byteArrayOf(), 0)
    @Test fun ordinaryAndCompressedObjectRunsKeepTheirWidths() {
        val full = byteArrayOf(32, 4, 0, 0)
        assertEquals(listOf(16L to false, 24L to false), decoder.stackObjectReferences(full, 0))
        assertEquals(decoder.stackReferences(full, 0), decoder.stackObjectReferences(full, 0))
        assertEquals(listOf(8L to true, 12L to true), decoder.stackObjectReferences(byteArrayOf(16, 3, 0, 0), 0))
    }
    @Test fun derivedInteriorPointersAreExcludedButTheirBaseRemains() {
        val full = byteArrayOf(32, 2, 1, 4, 4, 6, 0, 0)
        assertEquals(listOf(16L to false, 24L to false, 40L to false, 48L to false), decoder.stackReferences(full, 0))
        assertEquals(listOf(16L to false, 24L to false), decoder.stackObjectReferences(full, 0))
        val compressed = byteArrayOf(8, 1, 1, 1, 4, 0, 0)
        assertEquals(listOf(4L to true, 8L to true, 16L to true), decoder.stackReferences(compressed, 0))
        assertEquals(listOf(4L to true, 8L to true), decoder.stackObjectReferences(compressed, 0))
    }
    @Test fun absentEmptyAndTruncatedMapsRemainDistinct() {
        assertNull(decoder.stackObjectReferences(byteArrayOf(0, 0), -1))
        assertEquals(emptyList(), decoder.stackObjectReferences(byteArrayOf(), -2))
        assertNull(decoder.stackObjectReferences(byteArrayOf(32), 0))
        assertNull(decoder.stackObjectReferences(byteArrayOf(0, 0), 2))
    }
}
