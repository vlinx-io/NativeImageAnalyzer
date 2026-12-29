package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.RuntimeEnumConstruction as R
import io.vlinx.image.analyzer.core.RuntimeEnumSource
import org.junit.jupiter.api.Test
import kotlin.test.*

class RuntimeEnumConstructionTest {
    private fun word(offset: Long, value: Long) = R.Write(offset, ByteArray(4) { (value ushr (8 * it)).toByte() })

    @Test fun packedStateUsesProvedLayoutAndUnsignedCompressedNames() {
        val writes = listOf(word(4, 0xf0000001), R.Write(8, byteArrayOf(2, 0, 0, 0) + ByteArray(28)))
        assertEquals(R.Identity("THIRD", 2), R.identity(writes, 4, 8) { if (it == 0x780000008) "THIRD" else null })
        assertNull(R.identity(writes, 8, 4) { if (it == 0x780000008) "THIRD" else null })
        assertNull(R.identity(writes.drop(1), 4, 8) { "THIRD" })
        assertNull(R.identity(writes + word(8, 1), 4, 8) { "THIRD" })
        assertNull(R.identity(writes, 4, 8) { "not a name" })
    }

    @Test fun completeUniqueOrdinalsAreRequired() {
        assertTrue(R.validSequence(listOf(R.Identity("B", 1), R.Identity("A", 0))))
        for (bad in listOf(emptyList(), listOf(R.Identity("A", 1)),
            listOf(R.Identity("A", 0), R.Identity("A", 1)),
            listOf(R.Identity("A", 0), R.Identity("B", 0)))) assertFalse(R.validSequence(bad))
    }

    @Test fun allocationsCannotRepeatOrBeSkippedOnNormalReturn() {
        val graph = mapOf(1L to listOf(2L), 2L to listOf(3L, 4L), 3L to listOf(5L), 4L to emptyList(), 5L to emptyList())
        assertTrue(R.onceOnNormalPaths(1, 2, setOf(5), graph)) // exceptional termination at 4 is allowed
        assertFalse(R.onceOnNormalPaths(1, 3, setOf(4, 5), graph))
        assertFalse(R.onceOnNormalPaths(1, 2, setOf(5), graph + (3L to listOf(2L, 5L))))
        assertFalse(R.onceOnNormalPaths(1, 9, setOf(5), graph))
    }

    @Test fun anonymousTypeLoweringDoesNotRewriteLiteralsCommentsOrLongerNames() {
        val alias = mapOf("p.E\$1" to "p.E")
        val code = "p.E\$1 a = (p.E\$1) p.E\$1.value; p.E\$10 b; String s = \"p.E\$1 \\\" p.E\$1\"; // p.E\$1\n/* p.E\$1 */"
        val wanted = "p.E a = (p.E) p.E.value; p.E\$10 b; String s = \"p.E\$1 \\\" p.E\$1\"; // p.E\$1\n/* p.E\$1 */"
        assertEquals(wanted, RuntimeEnumSource.lower(code, alias))
    }
}
