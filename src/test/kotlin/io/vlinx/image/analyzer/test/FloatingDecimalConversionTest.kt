package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.FloatingDecimalConversion
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FloatingDecimalConversionTest {
    @Test fun requiresTheActualPublicWrapperAndPrivateReceiver() {
        val owner = "jdk.internal.math.FloatToDecimal"
        val frames = listOf("$owner.toString", "java.lang.Float.toString", "java.lang.String.valueOf")
        assertEquals("java.lang.Float.toString", FloatingDecimalConversion.publicCall("$owner.toDecimalString", frames, "Class{$owner}_7"))
        assertNull(FloatingDecimalConversion.publicCall("$owner.toDecimalString", emptyList(), "Class{$owner}_7"))
        assertNull(FloatingDecimalConversion.publicCall("$owner.appendDecimalTo", frames, "Class{$owner}_7"))
        assertNull(FloatingDecimalConversion.publicCall("$owner.toDecimalString", frames, "arg0"))
    }
    @Test fun escapingOrReadArraysCannotBeDiscardedAsScratch() {
        val receiver = "Class{jdk.internal.math.FloatToDecimal}_7"
        val stores = listOf("Class{[B}_4.length = 15", "Class{[B}_4[14] = 0", "$receiver.f_4 = Class{[B}_4")
        assertEquals(setOf(0, 1, 2), FloatingDecimalConversion.scratchWrites(receiver, stores))
        assertTrue(FloatingDecimalConversion.scratchWrites(receiver, stores + "use(Class{[B}_4)").isEmpty())
        assertTrue(FloatingDecimalConversion.scratchWrites(receiver, stores + "ret_1 = Class{[B}_4[0]").isEmpty())
        assertTrue(FloatingDecimalConversion.scratchWrites(receiver, stores + "Class{Other}_1.f_4 = Class{[B}_4").isEmpty())
    }
}
