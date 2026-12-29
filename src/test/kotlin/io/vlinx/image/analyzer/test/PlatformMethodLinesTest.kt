package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PlatformMethodLinesTest {
    @Test fun bootstrapClassDescriptorsRetainOverloads() {
        val methods = PlatformMethodLines.methods("java.lang.Integer").filter { it.name == "toString" }
        assertTrue(methods.any { it.descriptor == "(I)Ljava/lang/String;" && it.isStatic && it.lines.isNotEmpty() })
        assertTrue(methods.any { it.descriptor == "(II)Ljava/lang/String;" && it.parameterCount == 2 })
        assertTrue(methods.any { it.parameterCount == 0 && !it.isStatic })
        assertTrue(PlatformMethodLines.methods(javaClass.name).isEmpty())
    }

    @Test fun allNativeLinesMustIdentifyOneOverload() {
        val one = PlatformMethodLines.Shape("convert", "(I)Ljava/lang/String;", true, setOf(10, 11, 12))
        val two = PlatformMethodLines.Shape("convert", "(II)Ljava/lang/String;", true, setOf(20, 21, 22))
        assertEquals(one, PlatformMethodLines.select(listOf(one, two), "convert", setOf(10, 12)))
        assertNull(PlatformMethodLines.select(listOf(one, two), "convert", setOf(10, 22)))
        assertNull(PlatformMethodLines.select(listOf(one, one), "convert", setOf(10, 12)))
        assertNull(PlatformMethodLines.select(listOf(one), "convert", setOf(10)))
    }

    @Test fun arraysAndWideArgumentsEachHaveOneJavaParameter() {
        assertEquals(4, PlatformMethodLines.Shape("f", "([[ILjava/lang/String;JD)V", true, emptySet()).parameterCount)
    }
}
