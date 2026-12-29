package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.Signatures
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ForwardedParameterWidthsTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!

    @Test fun untouchedNativeArgumentStillConsumesTheCallersReferenceInput() {
        val f = graph("mov rsi, 0", "call 100", "ret")
        assertEquals("rdi", Signatures.forwardedReferenceEntry(f, 1, "rdi", "java.lang.String", Signatures.EntryRead(8, false)))
        assertNull(Signatures.forwardedReferenceEntry(f, 1, "rdi", "java.lang.String", null))
        assertNull(Signatures.forwardedReferenceEntry(f, 1, "rdi", "?", Signatures.EntryRead(8, false)))
    }

    @Test fun copiedReferenceMustPreserveAllBitsAndHaveAnActualConsumer() {
        val f = graph("mov rdi, rsi", "call 100", "ret")
        assertEquals("rsi", Signatures.forwardedReferenceEntry(f, 1, "rdi", "java.lang.Object", Signatures.EntryRead(8, true)))
        for (code in listOf("mov edi, esi", "lea rdi, [rsi + 8]", "mov rdi, 7", "call 99")) {
            assertNull(Signatures.forwardedReferenceEntry(graph(code, "call 100", "ret"), 1,
                "rdi", "java.lang.Object", Signatures.EntryRead(8, true)))
        }
        assertNull(Signatures.forwardedReferenceEntry(f, 1, "rdi", "java.lang.Object", Signatures.EntryRead(4, false)))
    }

    @Test fun unknownNominalTypeDoesNotHideAnActualPointerOrScalarRead() {
        assertEquals(setOf(8), Signatures.parameterUseWidths("rsi", "?", Signatures.EntryRead(8, true), emptySet()))
        assertEquals(setOf(4), Signatures.parameterUseWidths("rdx", "?", Signatures.EntryRead(4, false), emptySet()))
        assertEquals(setOf(8), Signatures.parameterUseWidths("rcx", "?", null, setOf(8)))
        assertEquals(setOf(4, 8), Signatures.parameterUseWidths("r8", "?", Signatures.EntryRead(4, false), setOf(8)))
    }

    @Test fun missingConsumptionCannotInventAnArgumentFromASignature() {
        for (type in listOf("?", "api.Input", "int", "double"))
            assertEquals(emptySet(), Signatures.parameterUseWidths("rdi", type, null, emptySet()))
    }

    @Test fun unknownVectorsAndInvalidWidthsCannotChooseAScalarAbi() {
        assertEquals(emptySet(), Signatures.parameterUseWidths("xmm0", "?", Signatures.EntryRead(16, false), emptySet()))
        assertEquals(emptySet(), Signatures.parameterUseWidths("rdi", "?", Signatures.EntryRead(16, false), setOf(0, 32)))
    }

    @Test fun knownScalarContractsRetainTheirExistingAbiWidth() {
        assertEquals(setOf(4), Signatures.parameterUseWidths("xmm0", "float", Signatures.EntryRead(16, false), emptySet()))
        assertEquals(setOf(8), Signatures.parameterUseWidths("xmm0", "double", Signatures.EntryRead(16, false), emptySet()))
        assertEquals(setOf(4), Signatures.parameterUseWidths("rdi", "char", Signatures.EntryRead(8, false), emptySet()))
        assertEquals(setOf(8), Signatures.parameterUseWidths("rsi", "api.Input", null, setOf(8)))
    }
}
