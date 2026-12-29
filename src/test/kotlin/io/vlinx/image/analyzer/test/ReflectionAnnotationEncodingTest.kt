package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReflectionAnnotationEncoding
import io.vlinx.image.analyzer.core.ReflectionMethodEncoding.Blob
import java.io.ByteArrayOutputStream
import java.io.DataOutputStream
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReflectionAnnotationEncodingTest {
    private fun bytes(hex: String) = hex.chunked(2).map { it.toInt(16).toByte() }.toByteArray()
    private val classes = MutableList(12026) { "" }.also {
        it[0x2c66] = "org.springframework.context.event.EventListener"
        it[0x2ef8] = "org.springframework.web.bind.annotation.GetMapping"
        it[0x2ef9] = "org.springframework.web.bind.annotation.RequestParam"
    }
    private val strings = MutableList(34092) { "" }.also {
        it[0x67] = "value"; it[0x1363] = "produces"; it[0x852a] = "/quote"
        it[0x852b] = "text/plain"; it[0x76be] = "quantity"
    }
    private fun decode(data: ByteArray, kinds: (String) -> Int? = { 0x2000 }) =
        ReflectionAnnotationEncoding.annotations(data, Blob(0, data.size), classes, strings, kinds)
    private val route = bytes("000100002ef80002000000675b0001730000852a000013635b0001730000852b")

    @Test fun realImageMethodAndParameterAnnotationsUseFixedBigEndianIndices() {
        assertEquals(listOf("@org.springframework.context.event.EventListener"), decode(bytes("000100002c660000")))
        assertEquals(listOf("@org.springframework.web.bind.annotation.GetMapping(value = {\"/quote\"}, produces = {\"text/plain\"})"), decode(route))
        val p = bytes("01000100002ef900010000006773000076be")
        assertEquals(listOf(listOf("@org.springframework.web.bind.annotation.RequestParam(value = \"quantity\")")),
            ReflectionAnnotationEncoding.parameters(p, Blob(0, p.size), 1, classes, strings) { 0x2000 })
        assertNull(ReflectionAnnotationEncoding.parameters(p, Blob(0, p.size), 2, classes, strings) { 0x2000 })
    }

    @Test fun truncatedOrTrailingBytesCannotProducePartialDeclarations() {
        for (n in route.indices) assertNull(decode(route.copyOf(n)), "prefix $n")
        assertNull(decode(route + byteArrayOf(0)))
        assertNull(ReflectionAnnotationEncoding.annotations(route, Blob(-1, 1), classes, strings) { 0x2000 })
        assertNull(ReflectionAnnotationEncoding.annotations(route, Blob(Int.MAX_VALUE, 1), classes, strings) { 0x2000 })
    }

    @Test fun typeIdentityAndDuplicateMembersAreChecked() {
        assertNull(decode(route) { null }); assertNull(decode(route) { 1 })
        val duplicate = route.copyOf().also { it[22] = 0; it[23] = 0x67 }
        assertNull(decode(duplicate))
        val wrongType = route.copyOf().also { it[2] = -1 }
        assertNull(decode(wrongType))
    }

    private fun payload(value: DataOutputStream.() -> Unit): ByteArray {
        val out = ByteArrayOutputStream()
        DataOutputStream(out).apply { writeShort(1); writeInt(0); writeShort(1); writeInt(0); value() }
        return out.toByteArray()
    }
    private fun value(data: ByteArray, names: List<String> = listOf("value"), types: List<String> = listOf("a.Mark")): String? =
        ReflectionAnnotationEncoding.annotations(data, Blob(0, data.size), types, names) {
            if (it == "a.Choice") 0x4000 else 0x2000
        }?.single()

    @Test fun stringsAndCharactersAreEscapedWithoutChangingTheirValues() {
        val s = "quote\" slash\\\n\r\t\u0000\u007f\uD800"
        assertEquals("@a.Mark(value = \"quote\\\" slash\\\\\\n\\r\\t\\000\\177\\ud800\")",
            value(payload { writeByte('s'.code); writeInt(1) }, listOf("value", s)))
        assertEquals("@a.Mark(value = '\\'')", value(payload { writeByte('C'.code); writeShort('\''.code) }))
    }

    @Test fun primitiveExtremesKeepJavaConstantTypes() {
        assertEquals("@a.Mark(value = -9223372036854775808L)", value(payload { writeByte('J'.code); writeLong(Long.MIN_VALUE) }))
        assertEquals("@a.Mark(value = (byte) -128)", value(payload { writeByte('B'.code); writeByte(-128) }))
        assertEquals("@a.Mark(value = (short) -32768)", value(payload { writeByte('S'.code); writeShort(-32768) }))
        assertEquals("@a.Mark(value = -0.0f)", value(payload { writeByte('F'.code); writeFloat(-0.0f) }))
        assertEquals("@a.Mark(value = (0.0d / 0.0d))", value(payload { writeByte('D'.code); writeDouble(Double.NaN) }))
        assertEquals("@a.Mark(value = true)", value(payload { writeByte('Z'.code); writeByte(1) }))
        assertNull(value(payload { writeByte('Z'.code); writeByte(2) }))
    }

    @Test fun classEnumNestedAnnotationAndEmptyArrayValuesAreRepresentable() {
        assertEquals("@a.Mark(value = int[][].class)", value(payload { writeByte('c'.code); writeInt(1) }, types = listOf("a.Mark", "[[I")))
        assertEquals("@a.Mark(value = a.Choice.YES)", value(payload { writeByte('e'.code); writeInt(1); writeInt(1) },
            listOf("value", "YES"), listOf("a.Mark", "a.Choice")))
        assertEquals("@a.Mark(value = @a.Inner)", value(payload { writeByte('@'.code); writeInt(1); writeShort(0) }, types = listOf("a.Mark", "a.Inner")))
        assertEquals("@a.Mark(value = {})", value(payload { writeByte('['.code); writeShort(0) }))
    }

    @Test fun exceptionProxiesAmbiguousNestedNamesAndMalformedIdentifiersAreRejected() {
        assertNull(value(payload { writeByte('E'.code); writeInt(0) }))
        assertNull(value(payload { writeByte('c'.code); writeInt(1) }, types = listOf("a.Mark", "a.Outer\$Inner")))
        assertNull(value(payload { writeByte('s'.code); writeInt(0) }, names = listOf("class")))
        assertNull(value(payload { writeByte('c'.code); writeInt(1) }, types = listOf("a.Mark", "void[]")))
    }

    @Test fun unboundedNestingIsRejectedAndMissingBlobsMeanNoAnnotations() {
        assertNull(value(payload { repeat(40) { writeByte('['.code); writeShort(1) }; writeByte('I'.code); writeInt(1) }))
        assertEquals(emptyList(), ReflectionAnnotationEncoding.annotations(byteArrayOf(), null, classes, strings) { 0x2000 })
        assertEquals(listOf(emptyList(), emptyList()), ReflectionAnnotationEncoding.parameters(byteArrayOf(), null, 2, classes, strings) { 0x2000 })
    }
}
