package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ReferenceJoins
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ReferenceJoinsTest {
    @Test fun interfaceAndImplementationDoNotRequireCommonSuperclassChain() {
        val ancestors = mapOf(
            "Value" to setOf("Value", "Expr", "java.lang.Object"),
            "Pair" to setOf("Pair", "Expr", "java.lang.Object"),
            "Expr" to setOf("Expr"),
            "Other" to setOf("Other", "java.lang.Object")
        )
        fun join(vararg types: String) = ReferenceJoins.common(types.toList(),
            { a, b -> b in ancestors[a].orEmpty() },
            { a -> if (a == "Expr") listOf(a) else listOf(a, "java.lang.Object") },
            { a -> ancestors[a].orEmpty().filterTo(HashSet()) { it == "Expr" } })
        assertEquals("Expr", join("Value", "Expr"))
        assertEquals("Expr", join("Expr", "Value"))
        assertEquals("Expr", join("Value", "Pair", "Expr"))
        assertEquals("Expr", join("Value", "Pair"))
        assertEquals("java.lang.Object", join("Value", "Other"))
        assertEquals("Value", join("Value", "Value"))
        assertNull(join())
    }
}
