package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformArrayGetter
import org.junit.jupiter.api.Test
import kotlin.test.*

class PlatformBytecodeTest {
    @Test fun bootstrapGetterAndResourcePipelineAgree() {
        val getters = PlatformArrayGetter.contracts("java.text.DateFormatSymbols")
        val shortDays = getters.single { it.getter == "getShortWeekdays" }
        assertEquals("shortWeekdays", shortDays.field.name)
        assertEquals("DayAbbreviations", shortDays.resourceKey)
        assertEquals("toOneBasedArray", shortDays.converter.name)
        assertEquals("initializeData", shortDays.initializer)
        assertTrue(getters.any { it.getter == "getWeekdays" && it.resourceKey == "DayNames" })
        assertTrue(PlatformBytecode.methods(javaClass.name).isEmpty())
    }
    @Test fun operandBytesAreNeverDecodedAsInstructions() {
        assertEquals(listOf(0, 3, 9), PlatformBytecode.offsets(byteArrayOf(17, -86, -85, -60, -124, 0, 1, 0, 2, -79)))
        assertFailsWith<IllegalArgumentException> { PlatformBytecode.offsets(byteArrayOf(17, 0)) }
        assertFailsWith<IllegalStateException> { PlatformBytecode.offsets(byteArrayOf(-60, 0)) }
    }
    @Test fun switchesRequireCompleteBoundedTables() {
        val lookup = byteArrayOf(-85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -79)
        assertEquals(listOf(0, 20), PlatformBytecode.offsets(lookup))
        assertFailsWith<IllegalArgumentException> { PlatformBytecode.offsets(lookup.copyOf(19)) }
        val negative = lookup.clone(); negative[8] = -1
        assertFailsWith<IllegalArgumentException> { PlatformBytecode.offsets(negative) }
    }

    @Test fun boxedParsingWrapperCarriesItsRealRadixAndLines() {
        for (owner in listOf("java.lang.Integer", "java.lang.Long")) {
            val descriptor = "(Ljava/lang/String;)L${owner.replace('.', '/')};"
            val wrapper = PlatformBytecode.methods(owner).single { it.name == "valueOf" && it.descriptor == descriptor }
            assertEquals(10, wrapper.instructions[1].intConstant)
            assertTrue(wrapper.sourceLines.isNotEmpty())
            assertEquals("valueOf", wrapper.instructions[3].member?.name)
        }
    }

    @Test fun readClassExtractsFieldsAndGenericSignatures() {
        val bytes = PlatformBytecodeTest::class.java.getResourceAsStream("/java/util/List.class")
            ?: PlatformBytecodeTest::class.java.classLoader.getResourceAsStream("java/util/List.class")
        val classBytes = bytes?.use { it.readBytes() }
            ?: ClassLoader.getPlatformClassLoader().getResourceAsStream("java/util/List.class")!!.use { it.readBytes() }
        val info = PlatformBytecode.readClass(classBytes)
        assertNotNull(info.signature)
        assertTrue(info.methods.any { it.name == "get" && it.genericSignature != null })
        val intBytes = ClassLoader.getPlatformClassLoader().getResourceAsStream("java/lang/Integer.class")!!.use { it.readBytes() }
        val intInfo = PlatformBytecode.readClass(intBytes)
        assertTrue(intInfo.fields.any { it.name == "MAX_VALUE" && it.descriptor == "I" && (it.access and 0x0019) == 0x0019 })
        assertTrue(intInfo.fields.any { it.name == "TYPE" && it.descriptor == "Ljava/lang/Class;" })
    }
}
