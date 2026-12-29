package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class Utf16StoresTest {
    private fun word(offset: Long, value: Long) = Utf16Stores.Write(offset, 2, Expr.Const(value, 2))

    @Test fun initializationThenCharacterPreservesAllSixteenBits() {
        for (value in listOf(0L, 0xffL, 0x100L, 0x4e2dL, 0xd800L, 0xffffL))
            assertEquals(listOf(Expr.Const(value, 2)), Utf16Stores.units(2, listOf(word(0, 0), word(0, value))))
    }

    @Test fun multipleUnitsKeepOrderAndDoNotCombineSurrogatePairs() {
        assertEquals(listOf(Expr.Const(0xd83d, 2), Expr.Const(0xde00, 2)),
            Utf16Stores.units(4, listOf(word(2, 0xde00), word(0, 0xd83d))))
    }

    @Test fun holesMisalignmentAndWrongWidthsAreRejected() {
        assertNull(Utf16Stores.units(4, listOf(word(0, 1))))
        for (offset in listOf(-2L, 1L, 2L, Long.MAX_VALUE))
            assertNull(Utf16Stores.units(2, listOf(word(offset, 1))))
        assertNull(Utf16Stores.units(2, listOf(Utf16Stores.Write(0, 1, Expr.Const(1, 1)))))
        assertNull(Utf16Stores.units(3, listOf(word(0, 1))))
    }
}
