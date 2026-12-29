package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformClassConstants
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PlatformClassConstantsTest {
    @Test fun bootstrapLongFieldsAndMethodOperandsAreReadFromClassBytes() {
        assertEquals(Long.MAX_VALUE, PlatformClassConstants.longField("java.lang.Long", "MAX_VALUE"))
        val mask = assertNotNull(PlatformClassConstants.longField("java.util.Random", "mask"))
        assertTrue(mask > 0 && (mask and (mask + 1)) == 0L)
        assertNotNull(PlatformClassConstants.longField("java.util.Random", "multiplier"))
        assertNotNull(PlatformClassConstants.longField("java.util.Random", "addend"))
        val literals = assertNotNull(PlatformClassConstants.longLiterals("java.util.Random", "seedUniquifier", "()J"))
        assertEquals(1, literals.size)
    }

    @Test fun otherPrimitiveKindsMissingMembersAndApplicationClassesAreUnknown() {
        assertNull(PlatformClassConstants.longField("java.lang.Integer", "MAX_VALUE"))
        assertNull(PlatformClassConstants.longField("java.util.Random", "unknownField"))
        assertNull(PlatformClassConstants.longLiterals("java.util.Random", "unknownMethod", "()J"))
        assertNull(PlatformClassConstants.longField(javaClass.name, "UNKNOWN"))
    }
}
