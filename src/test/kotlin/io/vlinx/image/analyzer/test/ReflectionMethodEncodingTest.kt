package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReflectionMethodEncoding
import java.io.ByteArrayOutputStream
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReflectionMethodEncodingTest {
    // Unmodified method table bytes from the real HTTP native image. The table
    // exercises signed modifier flags and NO_DATA, not an encoder round trip.
    private val actual = ("02c1fdfcfcfcfafcfcfcfc0cd42d01f8e6009a000008000100002c660000" +
        "fffcfcfcfcfcfcfcfcfc0cfffcfcfcfcfcfcfcfcfc0c0501fcdf0200d833" +
        "c9fdfcfcfcfafcfcfcfc0cf2d00701e0439a0000fffcfcfcfcfcfcfcfcfc0c" +
        "fffcfcfcfcfcfcfcfcfc0cfffcfcfcfcfcfcfcfcfc0c0501e2df040001")
        .chunked(2).map { it.toInt(16).toByte() }.toByteArray()
    private val classes = MutableList(7485) { "" }.also {
        it[7484] = "org.springframework.boot.web.context.WebServerInitializedEvent"
        it[77] = "void"; it[2256] = "[Ljava.lang.String;"
    }
    private val strings = MutableList(21114) { "" }.also { it[1546] = "ready"; it[21113] = "main" }
    private fun decode(bytes: ByteArray, start: Int = 0) =
        ReflectionMethodEncoding.methods(bytes, start, classes, strings, false)

    @Test fun actualImageRecordsKeepDeclaredTypesFlagsAndAccessorIdentity() {
        val records = assertNotNull(decode(actual))
        assertEquals(2, records.size)
        val ready = records[0]
        assertTrue(ready.complete)
        assertEquals("ready", ready.name)
        assertEquals(listOf("org.springframework.boot.web.context.WebServerInitializedEvent"), ready.parameters)
        assertEquals("void", ready.returnType)
        assertEquals(1, ready.modifiers)
        assertEquals(1740, ready.accessor)
        assertEquals(8, ready.annotations?.size)
        assertNull(ready.parameterAnnotations)
        val main = records[1]
        assertEquals("main", main.name)
        assertEquals(listOf("[Ljava.lang.String;"), main.parameters)
        assertEquals(9, main.modifiers)
        assertEquals(-1, main.accessor) // queried-only is not an invokable target
    }

    @Test fun truncationAndInvalidTableIndicesNeverYieldPartialSignatures() {
        for (end in actual.indices) assertNull(decode(actual.copyOf(end)), "prefix $end")
        assertNull(decode(actual, -1)); assertNull(decode(actual, actual.size))
        assertNull(ReflectionMethodEncoding.methods(actual, 0, classes.take(7484), strings, false))
        assertNull(ReflectionMethodEncoding.methods(actual, 0, classes, strings.take(21113), false))
        assertNull(ReflectionMethodEncoding.methods(actual, 0, classes.map { "" }, strings, false))
    }

    private class Bytes {
        val out = ByteArrayOutputStream()
        fun uv(input: Long) {
            var n = input.toULong()
            while (n >= 192uL) {
                val byte = 192uL + ((n - 192uL) and 63uL)
                out.write(byte.toInt()); n = (n - byte) shr 6
            }
            out.write(n.toInt())
        }
        fun sv(n: Int) = uv((n.toLong() shl 1) xor (n.toLong() shr 63))
        fun data() = out.toByteArray()
    }

    @Test fun heapAndReachableOnlyRecordsDoNotInventAnExecutableSignature() {
        val b = Bytes().apply {
            uv(2)
            uv((Int.MIN_VALUE or 0x40000001).toLong()); sv(7)
            uv(1); sv(1546); uv(0)
        }
        val records = assertNotNull(decode(b.data()))
        assertEquals(7, records[0].heapObject)
        assertNull(records[0].name); assertNull(records[0].accessor)
        assertFalse(records[1].complete)
        assertEquals("ready", records[1].name); assertNull(records[1].returnType)
        assertNull(records[1].accessor)
    }

    @Test fun conflictingFlagsOversizedCountsAndOverflowAreRejected() {
        for (flags in listOf(Int.MIN_VALUE or 0x20000000, Int.MIN_VALUE or 0x10000000, 0x00010000)) {
            val b = Bytes().apply { uv(1); uv(flags.toLong()); uv(0) }
            assertNull(decode(b.data()))
        }
        assertNull(decode(Bytes().apply { uv(65536) }.data()))
        assertNull(decode(byteArrayOf(1) + ByteArray(11) { 0xff.toByte() }))
        assertNull(decode(Bytes().apply { uv(1); uv(0x40000001); sv(-1) }.data()))
    }
}
