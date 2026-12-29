package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReflectionConstructorEncoding
import java.io.ByteArrayOutputStream
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReflectionConstructorEncodingTest {
    private class Bytes {
        val out = ByteArrayOutputStream()
        fun uv(input: Long) {
            var n = input.toULong()
            while (n >= 192uL) {
                val b = 192uL + ((n - 192uL) and 63uL)
                out.write(b.toInt())
                n = (n - b) shr 6
            }
            out.write(n.toInt())
        }
        fun sv(n: Int) = uv((n.toLong() shl 1) xor (n.toLong() shr 63))
        fun blob(bytes: ByteArray?) {
            if (bytes == null) {
                uv(-1L)
                return
            }
            uv(bytes.size.toLong())
            out.write(bytes)
        }
        fun data() = out.toByteArray()
    }

    @Test fun decodesCompleteAndQueriedConstructorRecordsWithReflectParameters() {
        val classes = listOf("", "int", "java.lang.RuntimeException")
        val members = listOf("", "rate", "(I)V")
        val annBytes = byteArrayOf(1, 2, 3)
        val pannBytes = byteArrayOf(4, 5)
        val rpBytes = Bytes().apply {
            uv(1)
            sv(1) // "rate"
            uv(0x0010) // FINAL
        }.data()

        val encoded = Bytes().apply {
            uv(2)
            // Record 0: complete public (int) constructor with throws, signature, annotations, reflectParameters, accessor
            uv((Int.MIN_VALUE or 0x0001).toLong())
            uv(1); sv(1) // 1 param: int
            uv(1); sv(2) // 1 exception: java.lang.RuntimeException
            sv(2) // generic signature index
            blob(annBytes)
            blob(pannBytes)
            blob(null) // typeAnnotations NO_DATA
            blob(rpBytes)
            sv(42) // accessor index
            // Record 1: incomplete queried constructor (parameters from memberNames, no throws/annotations)
            uv(0x0001L)
            uv(1); sv(2)
        }.data()

        val records = assertNotNull(ReflectionConstructorEncoding.constructors(encoded, 0, classes, members))
        assertEquals(2, records.size)

        val complete = records[0]
        assertTrue(complete.complete)
        assertEquals(1, complete.modifiers)
        assertEquals(listOf("int"), complete.parameters)
        assertEquals(listOf("java.lang.RuntimeException"), complete.exceptions)
        assertEquals("(I)V", complete.signature)
        assertEquals(3, complete.annotations?.size)
        assertEquals(2, complete.parameterAnnotations?.size)
        assertNull(complete.typeAnnotations)
        assertEquals(listOf(ReflectionConstructorEncoding.ReflectParameter("rate", 0x0010)), complete.reflectParameters)
        assertEquals(42, complete.accessor)
        assertNull(complete.heapObject)

        val incomplete = records[1]
        assertFalse(incomplete.complete)
        assertEquals(listOf("(I)V"), incomplete.parameters)
        assertNull(incomplete.accessor)
    }

    @Test fun supportsInHeapConstructorRecords() {
        val encoded = Bytes().apply {
            uv(1)
            uv((Int.MIN_VALUE or (1 shl 30) or 0x0001).toLong())
            sv(19)
        }.data()
        val records = assertNotNull(ReflectionConstructorEncoding.constructors(encoded, 0, listOf("a"), listOf("b")))
        assertEquals(1, records.size)
        assertTrue(records[0].complete)
        assertEquals(19, records[0].heapObject)
        assertNull(records[0].parameters)
    }

    @Test fun rejectsTruncatedAndConflictingConstructorMetadata() {
        for (badFlags in listOf(
            Int.MIN_VALUE or (1 shl 29),
            Int.MIN_VALUE or (1 shl 28),
            (1 shl 29) or (1 shl 28),
            0x00010000
        )) {
            val encoded = Bytes().apply { uv(1); uv(badFlags.toLong()); uv(0) }.data()
            assertNull(ReflectionConstructorEncoding.constructors(encoded, 0, listOf("int"), listOf("a")))
        }
        assertNull(ReflectionConstructorEncoding.constructors(byteArrayOf(1), -1, listOf("int"), listOf("a")))
        assertNull(ReflectionConstructorEncoding.constructors(byteArrayOf(1), 0, emptyList(), listOf("a")))
        val truncatedRp = Bytes().apply {
            uv(1)
            uv((Int.MIN_VALUE or 0x0001).toLong())
            uv(0); uv(0); sv(-1)
            blob(null); blob(null); blob(null)
            blob(byteArrayOf(1)) // claims 1 reflect param but has no fields
            sv(-1)
        }.data()
        assertNull(ReflectionConstructorEncoding.constructors(truncatedRp, 0, listOf("int"), listOf("a")))
    }
}
