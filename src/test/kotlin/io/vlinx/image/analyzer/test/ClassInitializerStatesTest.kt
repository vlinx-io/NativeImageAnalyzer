package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.ClassInitializerStates as S
import org.junit.jupiter.api.Test
import kotlin.test.*

class ClassInitializerStatesTest {
    private fun records(size: Int = 40, state: Int = 8, flag: Int = 28): Map<Long, ByteArray> {
        val a = ByteArray(size) { 42 }; a[state] = 32; a[flag] = 0
        val b = a.copyOf(); b[flag] = 1; b[size - 1] = 17
        return linkedMapOf(800L to a, 900L to b)
    }
    @Test fun onlyTheIndependentlyBoundFlagDeterminesAbsence() {
        assertEquals(800L, S.withoutInitializer(records(), 8, 28))
        assertEquals(800L, S.withoutInitializer(records(48, 16, 5), 16, 5))
        assertNull(S.withoutInitializer(records(), 8, 32))
    }
    @Test fun nonBooleanValuesAndAmbiguousFlagsAreRejected() {
        for (value in listOf(0, 2, 127, 255)) {
            val r = records(); r.getValue(900)[28] = value.toByte()
            assertNull(S.withoutInitializer(r, 8, 28))
        }
    }
    @Test fun missingOrAmbiguousSingletonsCannotProveAbsence() {
        val r = records()
        assertNull(S.withoutInitializer(r.filterKeys { it == 800L }, 8, 28))
        assertNull(S.withoutInitializer(r + (1000L to r.getValue(800).copyOf()), 8, 28))
        assertNull(S.withoutInitializer(r + (900L to ByteArray(48)), 8, 28))
    }
    @Test fun stateIdentityBoundsAndOverlapAreChecked() {
        for (pair in listOf(0 to 28, 8 to 0, 8 to 8, 9 to 28, 40 to 28, 8 to 40))
            assertNull(S.withoutInitializer(records(), pair.first, pair.second))
        val r = records(); r.getValue(900)[8] = 33
        assertNull(S.withoutInitializer(r, 8, 28))
        r.values.forEach { for (i in 8..11) it[i] = 0 }; assertNull(S.withoutInitializer(r, 8, 28))
    }
    private val hierarchy = mapOf("child" to S.Parents("base", listOf("left", "right")),
        "base" to S.Parents("root", emptyList()), "root" to S.Parents(null, emptyList()),
        "left" to S.Parents(null, listOf("shared")), "right" to S.Parents(null, listOf("shared")),
        "shared" to S.Parents(null, emptyList()))
    @Test fun EverySuperclassAndInterfaceMustHaveAnAbsenceProof() {
        assertEquals(hierarchy.keys, S.closure("child", hierarchy::get) { true })
        for (blocked in hierarchy.keys) assertNull(S.closure("child", hierarchy::get) { it != blocked })
        assertNull(S.closure("missing", hierarchy::get) { true })
        assertNull(S.closure("child", (hierarchy - "shared")::get) { true })
    }
    @Test fun CyclesAreRejectedButSharedInterfaceDiamondsAreNot() {
        val cycle = hierarchy + ("root" to S.Parents("child", emptyList()))
        assertNull(S.closure("child", cycle::get) { true })
        assertNotNull(S.closure("child", hierarchy::get) { true })
    }
}
