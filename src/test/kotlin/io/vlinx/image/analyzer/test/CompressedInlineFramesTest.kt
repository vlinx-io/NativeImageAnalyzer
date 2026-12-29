package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.meta.svm.SVMCodeInfoDecoder
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class CompressedInlineFramesTest {
    private fun signed(n: Int) = ((n shl 1) xor (n shr 31)).toByte()
    private fun decoder(bytes: ByteArray) = SVMCodeInfoDecoder(byteArrayOf(), byteArrayOf(), bytes, 0)
    private fun frame(cls: Int, name: Int, line: Int, successor: Int? = null): ByteArray =
        byteArrayOf(signed(cls), signed(if (successor == null) name else -name - 1), signed(line), 0, signed(7)) +
            (successor?.let { byteArrayOf(signed(it)) } ?: byteArrayOf())

    @Test fun successorFollowsLineBciAndMethodId() {
        val bytes = frame(1, 2, 13, 8) + byteArrayOf(0, 0) + frame(3, 4, -23)
        assertEquals(listOf(SVMCodeInfoDecoder.InlineFrame(1, 2, 10), SVMCodeInfoDecoder.InlineFrame(3, 4, 20)), decoder(bytes).decodeCompressedInlineStack(0))
    }

    @Test fun sharedFramesRestoreTheCallingSlicePosition() {
        val bytes = byteArrayOf(signed(-10)) + frame(5, 6, -33) + byteArrayOf(0, 0) + frame(1, 2, 13)
        assertEquals(listOf(SVMCodeInfoDecoder.InlineFrame(1, 2, 10), SVMCodeInfoDecoder.InlineFrame(5, 6, 30)), decoder(bytes).decodeCompressedInlineStack(0))
    }

    @Test fun truncatedAndCyclicSlicesAreNotPartialCallStacks() {
        assertNull(decoder(frame(1, 2, 13, 0)).decodeCompressedInlineStack(0))
        assertNull(decoder(frame(1, 2, 13, 90)).decodeCompressedInlineStack(0))
        assertNull(decoder(frame(1, 2, -13).dropLast(1).toByteArray()).decodeCompressedInlineStack(0))
    }
}
