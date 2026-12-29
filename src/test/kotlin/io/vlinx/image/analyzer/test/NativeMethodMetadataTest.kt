package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.NativeMethodMetadata
import io.vlinx.image.analyzer.meta.MetaMethod
import io.vlinx.image.analyzer.meta.svm.SVMMethodMapping
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeMethodMetadataTest {
    private val entry = SVMMethodMapping.MethodInfo(100, "Example", "write", 3)

    @Test fun exactMappedEntrySurvivesMissingDisassemblerFunction() {
        val found = assertNotNull(NativeMethodMetadata.choose(100, null, entry, 180))
        assertEquals(100L, found.addr); assertEquals(80, found.size)
        assertEquals("Example.write", found.name); assertEquals("", found.cCode)
    }

    @Test fun containingDisassemblerFunctionDoesNotReplaceRequestedEntry() {
        val parent = MetaMethod(80, 200, "merged")
        assertEquals(100L, NativeMethodMetadata.choose(100, parent, entry, 180)?.addr)
        assertNull(NativeMethodMetadata.choose(101, parent, entry, 180))
    }

    @Test fun rangeLookupWithoutExactEntryCannotInventMethodStart() {
        assertNull(NativeMethodMetadata.choose(101, null, entry, 180))
        assertNull(NativeMethodMetadata.choose(100, null, null, 180))
    }

    @Test fun missingReversedOverflowingAndExcessiveBoundsAreRejected() {
        for (next in listOf(-1L, 99L, 100L, 1_000_101L))
            assertNull(NativeMethodMetadata.choose(100, null, entry, next))
        assertNull(NativeMethodMetadata.choose(Long.MIN_VALUE, null, entry.copy(address = Long.MIN_VALUE), Long.MAX_VALUE))
    }

    @Test fun validDisassemblerExtentAndCodeArePreserved() {
        val decoded = MetaMethod(100, 12, "decoded").apply { cCode = "return;" }
        assertSame(decoded, NativeMethodMetadata.choose(100, decoded, entry, 180))
        assertEquals(80, NativeMethodMetadata.choose(100, MetaMethod(100, 0, "empty"), entry, 180)?.size)
    }
}
