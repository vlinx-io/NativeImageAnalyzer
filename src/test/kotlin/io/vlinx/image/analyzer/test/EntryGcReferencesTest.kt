package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class EntryGcReferencesTest {
    private fun prove(vararg code: String, roots: List<Pair<Long, Boolean>>? = listOf(8L to false)): Set<Loc> {
        val flow = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        return EntryGcReferences.prove(flow, SsaBuilder(flow).build()) { roots }
    }

    @Test fun fullEntryPointerInAnObjectRootIsAReference() {
        val code = arrayOf("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "call 100", "add rsp, 24", "ret")
        assertEquals(setOf(Loc.Reg("rsi")), prove(*code))
        assertTrue(prove(*code, roots = null).isEmpty())
        assertTrue(prove(*code, roots = emptyList()).isEmpty())
        assertTrue(prove(*code, roots = listOf(16L to false)).isEmpty())
        assertTrue(prove(*code, roots = listOf(8L to true)).isEmpty())
    }

    @Test fun narrowedAndComputedPointersAreNotUnchangedEntries() {
        for (prefix in listOf("mov esi, esi", "lea rsi, [rsi + 8]", "mov esi, 3"))
            assertTrue(prove("sub rsp, 24", prefix, "mov qword ptr [rsp + 8], rsi", "call 100", "ret").isEmpty())
    }

    @Test fun stackMotionAliasesAndEscapingStackAddressesCannotProveReferences() {
        assertTrue(prove("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "sub rsp, 8", "call 100", "ret").isEmpty())
        assertTrue(prove("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "mov rbp, rsp", "mov qword ptr [rbp + 8], rdx", "call 100", "ret").isEmpty())
        assertTrue(prove("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "lea rdi, [rsp + 8]", "call 100", "ret").isEmpty())
    }
}
