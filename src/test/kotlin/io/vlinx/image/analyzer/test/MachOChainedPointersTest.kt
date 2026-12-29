package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.binfile.MachOChainedPointers
import java.nio.ByteBuffer
import java.nio.ByteOrder
import org.junit.jupiter.api.Test
import kotlin.test.*

class MachOChainedPointersTest {
    private fun image(format: Int = 6): ByteArray {
        val data = ByteArray(0x4000); val b = ByteBuffer.wrap(data).order(ByteOrder.LITTLE_ENDIAN)
        b.putInt(0, 0xfeedfacf.toInt()); b.putInt(16, 3); b.putInt(20, 160)
        fun segment(at: Int, address: Long, offset: Long) {
            b.putInt(at, 0x19); b.putInt(at + 4, 72); b.putLong(at + 24, address)
            b.putLong(at + 32, 0x1000); b.putLong(at + 40, offset); b.putLong(at + 48, 0x1000)
        }
        segment(32, 0x40000000, 0); segment(104, 0x40003000, 0x1000)
        b.putInt(176, 0x80000034.toInt()); b.putInt(180, 16); b.putInt(184, 0x3000); b.putInt(188, 0x100)
        b.putInt(0x3004, 28); b.putInt(0x301c, 2); b.putInt(0x3024, 12)
        b.putInt(0x3028, 24); b.putShort(0x302c, 0x1000); b.putShort(0x302e, format.toShort())
        b.putLong(0x3030, 0x3000); b.putShort(0x303c, 1); b.putShort(0x303e, 0x20)
        b.putLong(0x1020, 0x555L or (2L shl 51)); b.putLong(0x1028, 0x777)
        return data
    }
    @Test fun followsRecordedChainsAndSegmentFileOffsets() {
        val pointers = MachOChainedPointers(image())
        assertEquals(0x40000555L, pointers.resolve(0x3020))
        assertEquals(0x40000777L, pointers.resolve(0x3028))
        assertNull(pointers.resolve(0x3024))
        assertEquals(0x555L, MachOChainedPointers(image(2)).resolve(0x3020))
    }
    @Test fun bindsUnsupportedFormatsAndTruncationAreUnknown() {
        val data = image(); ByteBuffer.wrap(data).order(ByteOrder.LITTLE_ENDIAN).putLong(0x1020, Long.MIN_VALUE or (2L shl 51))
        assertNull(MachOChainedPointers(data).resolve(0x3020))
        assertEquals(0x40000777L, MachOChainedPointers(data).resolve(0x3028))
        assertNull(MachOChainedPointers(image(1)).resolve(0x3020))
        assertNull(MachOChainedPointers(image().copyOf(0x303d)).resolve(0x3020))
    }
}
