package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.ReadOnlyRegions
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReadOnlyRegionsTest {
    @Test fun wholeLoadMustFitInFileBackedReadOnlyMapping() {
        val regions = ReadOnlyRegions().also { it.add(0x1000, 16, true) }
        assertTrue(regions.contains(0x1000, 8))
        assertTrue(regions.contains(0x1008, 8))
        assertFalse(regions.contains(0x1009, 8))
        assertFalse(regions.contains(0xfff, 4))
        assertFalse(regions.contains(0x1010, 1))
        assertFalse(regions.contains(0x1000, 0))
        assertFalse(regions.contains(Long.MAX_VALUE, 8))
    }

    @Test fun writableOverlapCannotBeFoldedAndAdjacentMappingsDoNotOverlap() {
        val regions = ReadOnlyRegions().also {
            it.add(0x1000, 32, true)
            it.add(0x1010, 32, false)
            it.add(Long.MAX_VALUE, 8, true)
        }
        assertTrue(regions.contains(0x1008, 8))
        assertFalse(regions.contains(0x100c, 8))
        assertFalse(regions.contains(0x1010, 4))
        assertFalse(regions.contains(0x1020, 4))
    }
}
