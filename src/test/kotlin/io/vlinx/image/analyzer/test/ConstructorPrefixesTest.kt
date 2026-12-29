package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ConstructorPrefixes
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstructorPrefixesTest {
    private val self = ConstructorPrefixes.Write(12, 4, null, true)
    private val empty = ConstructorPrefixes.Write(16, 4, 401000, false)
    private val zero = ConstructorPrefixes.Write(24, 8, 0, false)
    private fun prefix(target: Long = 500, vararg writes: ConstructorPrefixes.Write) =
        ConstructorPrefixes.Prefix(target, writes.mapIndexed { i, w -> i.toLong() to w }.toMap())

    @Test fun matchingIsIndependentOfInstructionAddresses() {
        val a = prefix(500, self, empty, zero)
        val b = ConstructorPrefixes.Prefix(500, mapOf(400L to empty, 420L to self, 440L to zero))
        assertTrue(a.sameState(b))
    }

    @Test fun differentCallsMissingFieldsAndChangedValuesAreRejected() {
        val a = prefix(500, self, empty, zero)
        assertFalse(a.sameState(prefix(600, self, empty, zero)))
        assertFalse(a.sameState(prefix(500, self, empty)))
        assertFalse(a.sameState(prefix(500, self, empty.copy(constant = 401001), zero)))
        assertFalse(a.sameState(prefix(500, self.copy(offset = 8), empty, zero)))
    }

    @Test fun referenceIdentityAndStorageWidthsRemainDistinct() {
        val a = prefix(500, self, empty, zero)
        assertFalse(a.sameState(prefix(500, self.copy(self = false, constant = 0), empty, zero)))
        assertFalse(a.sameState(prefix(500, self, empty.copy(width = 8), zero)))
    }
}
