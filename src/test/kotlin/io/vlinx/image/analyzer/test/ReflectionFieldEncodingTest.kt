package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReflectionFieldEncoding
import io.vlinx.image.analyzer.core.ReflectionAnnotationEncoding
import java.io.ByteArrayOutputStream
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReflectionFieldEncodingTest {
    private class Bytes {
        val out = ByteArrayOutputStream()
        fun uv(input: Long) {
            var n = input.toULong()
            while (n >= 192uL) {
                val b = 192uL + ((n - 192uL) and 63uL); out.write(b.toInt()); n = (n - b) shr 6
            }
            out.write(n.toInt())
        }
        fun sv(n: Int) = uv((n.toLong() shl 1) xor (n.toLong() shr 63))
        fun data() = out.toByteArray()
    }
    private val strings = listOf("amount", "value", "\${option:7}")
    private val classes = listOf("int", "example.Mark")
    private val annotation = "0001000000010001000000017300000002".chunked(2).map { it.toInt(16).toByte() }.toByteArray()
    private fun complete(offset: Int = 4, flags: Int = Int.MIN_VALUE or 2, trusted: Int = 0, deleted: Int = -1) = Bytes().apply {
        uv(1); uv(flags.toLong()); sv(0); sv(0); out.write(trusted); sv(-1)
        uv(annotation.size.toLong()); out.write(annotation); uv(-1); sv(offset); sv(deleted)
    }.data()
    private fun decode(data: ByteArray) = ReflectionFieldEncoding.fields(data, 0, classes, strings)

    @Test fun actualReachableOnlyFieldRecordNeverInventsAnOffsetOrAnnotation() {
        // Unmodified bytes at the original HTTP image's declared field table.
        val bytes = byteArrayOf(1, 0, 0xfe.toByte(), 0xf2.toByte(), 0x0b)
        val names = MutableList(30400) { "" }.also { it[30399] = "rate" }
        val field = assertNotNull(ReflectionFieldEncoding.fields(bytes, 0, classes, names)).single()
        assertEquals("rate", field.name); assertFalse(field.complete)
        assertNull(field.type); assertNull(field.offset); assertNull(field.annotations)
        assertNull(ReflectionFieldEncoding.bound(listOf(field), 4, "int", 16))
    }

    @Test fun completeRecordsRetainOffsetTypeAndExactAnnotationPayload() {
        val bytes = complete(); val field = assertNotNull(decode(bytes)).single()
        assertTrue(field.complete); assertEquals(2, field.modifiers)
        assertEquals("int", field.type); assertEquals(4, field.offset); assertEquals(false, field.trustedFinal)
        val blob = assertNotNull(field.annotations)
        assertContentEquals(annotation, bytes.copyOfRange(blob.offset, blob.offset + blob.size))
        assertEquals(field, ReflectionFieldEncoding.bound(listOf(field), 4, "int", 8))
    }

    @Test fun actualFieldInjectionRecordRequiresRealNullTableEvidenceForDeletedReason() {
        val bytes = "01c2fdfcfcfcfafcfcfcfc0cd0d70db6000011000100002c640001000000677300008349fffcfcfcfcfcfcfcfcfc0c0800"
            .chunked(2).map { it.toInt(16).toByte() }.toByteArray()
        val types = MutableList(11365) { "" }.also { it[91] = "int"; it[11364] = "org.springframework.beans.factory.annotation.Value" }
        val names = MutableList(33610) { "" }.also { it[103] = "value"; it[33608] = "rate"; it[33609] = "\${pricing.rate:7}" }
        val unproved = assertNotNull(ReflectionFieldEncoding.fields(bytes, 0, types, names))
        assertEquals("", unproved.single().deletedReason)
        assertNull(ReflectionFieldEncoding.bound(unproved, 4, "int", 16))
        val record = assertNotNull(ReflectionFieldEncoding.fields(bytes, 0, types, names, setOf(0))).single()
        assertEquals("rate", record.name); assertEquals("int", record.type)
        assertEquals(record, ReflectionFieldEncoding.bound(listOf(record), 4, "int", 16))
        assertEquals(listOf("@org.springframework.beans.factory.annotation.Value(value = \"\${pricing.rate:7}\")"),
            ReflectionAnnotationEncoding.annotations(bytes, record.annotations, types, names) { 0x2000 })
    }

    @Test fun truncatedIndicesFlagsAndTrustedFinalValuesFailClosed() {
        val bytes = complete()
        for (end in bytes.indices) assertNull(decode(bytes.copyOf(end)), "prefix $end")
        assertNull(decode(complete(trusted = 2)))
        assertNull(decode(complete(flags = Int.MIN_VALUE or 0x20000000)))
        assertNull(decode(complete(flags = Int.MIN_VALUE or 0x10000000)))
        assertNull(ReflectionFieldEncoding.fields(bytes, 0, emptyList(), strings))
        assertNull(ReflectionFieldEncoding.fields(bytes, 0, classes, emptyList()))
    }

    @Test fun HeapFieldsAndNonPositiveOrDeletedOffsetsRemainUnbound() {
        val bytes = Bytes().apply { uv(1); uv((Int.MIN_VALUE or 0x40000002).toLong()); sv(3) }.data()
        val heap = assertNotNull(decode(bytes)).single()
        assertEquals(3, heap.heapObject); assertNull(heap.offset)
        for (offset in listOf(Int.MIN_VALUE, -2, -1, 0, 2)) {
            val record = assertNotNull(decode(complete(offset)))
            assertEquals(offset, record.single().offset)
            assertNull(ReflectionFieldEncoding.bound(record, offset.toLong(), "int", 16))
        }
        assertNull(ReflectionFieldEncoding.bound(assertNotNull(decode(complete(deleted = 0))), 4, "int", 16))
    }

    @Test fun BindingRequiresNativeTypeBoundsAndUniqueInstanceLayout() {
        val field = assertNotNull(decode(complete())).single()
        assertNull(ReflectionFieldEncoding.bound(listOf(field), 4, "long", 16))
        assertNull(ReflectionFieldEncoding.bound(listOf(field), 4, "int", 7))
        assertNull(ReflectionFieldEncoding.bound(listOf(field.copy(modifiers = 10)), 4, "int", 16))
        assertNull(ReflectionFieldEncoding.bound(listOf(field, field.copy(name = "other")), 4, "int", 16))
        assertNull(ReflectionFieldEncoding.bound(listOf(field.copy(offset = 5)), 5, "int", 16))
    }

    @Test fun actualBeanFieldRecordProvesTheReferenceClassAndInjectionAnnotation() {
        val bytes = "01c2fdfcfcfcfafcfcfcfc0cf807e8cf01000008000100002c6a0000fffcfcfcfcfcfcfcfcfc0c0800"
            .chunked(2).map { it.toInt(16).toByte() }.toByteArray()
        val types = MutableList(11371) { "" }.also {
            it[8788] = "lab.http.PriceService"; it[11370] = "org.springframework.beans.factory.annotation.Autowired"
        }
        val names = MutableList(349) { "" }.also { it[348] = "service" }
        val records = assertNotNull(ReflectionFieldEncoding.fields(bytes, 0, types, names, setOf(0)))
        assertEquals("lab.http.PriceService", ReflectionFieldEncoding.declaredReference(records, 4, 16))
        assertEquals(listOf("@org.springframework.beans.factory.annotation.Autowired"),
            ReflectionAnnotationEncoding.annotations(bytes, records.single().annotations, types, names) { 0x2000 })
        // Names do not supply the layout/class proof.
        assertEquals("lab.http.PriceService", ReflectionFieldEncoding.declaredReference(records.map { it.copy(name = "unrelated") }, 4, 16))
    }

    @Test fun referenceMetadataRejectsPrimitiveIncompleteDeletedHeapAndAmbiguousRecords() {
        val primitive = assertNotNull(decode(complete())).single()
        assertNull(ReflectionFieldEncoding.declaredReference(listOf(primitive), 4, 16))
        val ref = primitive.copy(type = "example.Dependency")
        assertEquals("example.Dependency", ReflectionFieldEncoding.declaredReference(listOf(ref), 4, 16))
        for (bad in listOf(ref.copy(complete = false), ref.copy(deletedReason = ""), ref.copy(heapObject = 3),
            ref.copy(modifiers = 10), ref.copy(offset = -1), ref.copy(type = null)))
            assertNull(ReflectionFieldEncoding.declaredReference(listOf(bad), 4, 16))
        assertNull(ReflectionFieldEncoding.declaredReference(listOf(ref, ref.copy(type = "example.Other")), 4, 16))
        assertNull(ReflectionFieldEncoding.declaredReference(listOf(ref), 4, 7))
        assertNull(ReflectionFieldEncoding.declaredReference(listOf(ref.copy(offset = 5)), 5, 16))
    }

    @Test fun primitiveArrayIsAReferenceButScalarPrimitiveIsNot() {
        val field = assertNotNull(decode(complete())).single()
        assertEquals("int[]", ReflectionFieldEncoding.declaredReference(listOf(field.copy(type = "[I")), 4, 16))
        assertEquals("example.Dependency[][]", ReflectionFieldEncoding.declaredReference(listOf(field.copy(type = "[[Lexample.Dependency;")), 4, 16))
        for (type in listOf("boolean", "byte", "char", "short", "int", "long", "float", "double", "void", "?", ""))
            assertNull(ReflectionFieldEncoding.declaredReference(listOf(field.copy(type = type)), 4, 16))
    }
}
