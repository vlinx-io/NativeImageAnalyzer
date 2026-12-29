package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ConstantStoreChunks
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstantStoreChunksTest {
    @Test fun narrowKnownFieldsCannotCauseTheVectorTailToOverrun() {
        for (size in listOf(16, 32, 64)) for (base in 4L..15L) for (known in listOf(1, 2, 4, 8)) {
            val original = ByteArray(size) { (it * 37 + 11).toByte() }
            val restored = arrayListOf<Byte>()
            restored.addAll(original.take(known))
            var position = known
            while (position < size) {
                val width = ConstantStoreChunks.unknownWidth(base + position, size - position)
                assertTrue(width in setOf(1, 2, 4, 8) && position + width <= size)
                var value = 0L
                for (i in 0 until width) value = value or ((original[position + i].toLong() and 255) shl (8 * i))
                repeat(width) { restored.add((value ushr (it * 8)).toByte()) }
                position += width
            }
            assertContentEquals(original, restored.toByteArray())
        }
    }
    @Test fun tailsKeepOnlyBytesActuallyPresent() {
        assertEquals(1, ConstantStoreChunks.unknownWidth(8, 1))
        assertEquals(2, ConstantStoreChunks.unknownWidth(8, 2))
        assertEquals(2, ConstantStoreChunks.unknownWidth(8, 3))
        assertEquals(4, ConstantStoreChunks.unknownWidth(8, 7))
        assertEquals(8, ConstantStoreChunks.unknownWidth(8, 8))
        assertEquals(4, ConstantStoreChunks.unknownWidth(12, 8))
        assertFailsWith<IllegalArgumentException> { ConstantStoreChunks.unknownWidth(8, 0) }
    }
}
