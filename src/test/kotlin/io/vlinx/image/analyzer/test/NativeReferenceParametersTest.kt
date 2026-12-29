package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeReferenceParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeReferenceParametersTest {
    private fun graph(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, s ->
        NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
    })!!
    private val callee = graph("mov rax, rdi", "mov ecx, dword ptr [rax + 4]", "ret")
    private fun site(target: Int = 1000) = NativeReferenceParameters.CallSite(
        graph("call $target", "mov rdi, rax", "call 2000", "xor eax, eax", "ret"), 2)
    private fun infer(flow: NativeValueFlow = callee, sites: List<NativeReferenceParameters.CallSite> = listOf(site())) =
        NativeReferenceParameters.discover(flow, sites, { if (it == 1000L) "[I" else if (it == 1001L) "[J" else null }, { false })

    @Test fun arrayResultFlowsIntoTheNativeEntryWithoutUsingTextualIr() {
        assertEquals(mapOf("rdi" to "[I"), infer())
    }

    @Test fun unknownAndConflictingCallersDoNotEstablishAType() {
        assertNull(infer(sites = emptyList()))
        assertNull(infer(sites = listOf(site(), site(999))))
        assertNull(infer(sites = listOf(site(), site(1001))))
        assertNull(infer(sites = listOf(NativeReferenceParameters.CallSite(
            graph("call 1000", "mov rdi, rax", "add rdi, 8", "call 2000", "xor eax, eax", "ret"), 3))))
    }

    @Test fun incompleteOrNarrowEntrySignaturesAreRejected() {
        assertNull(infer(graph("mov eax, edi", "ret")))
        assertNull(infer(graph("mov rax, rdi", "add ecx, esi", "ret")))
        assertNull(infer(graph("mov rax, rdi", "movsd xmm1, xmm0", "ret")))
        assertNull(infer(graph("mov rax, rdi", "mov ecx, dword ptr [rsp + 16]", "ret")))
        assertNull(infer(graph("mov rax, rdi", "call 3000", "ret")))
        assertNull(infer(graph("mov rax, rdi", "test ecx, ecx", "je 3000", "ret")))
    }

    @Test fun consumedAndForwardedResultsNeedSeparateReturnReconstruction() {
        assertNull(infer(sites = listOf(NativeReferenceParameters.CallSite(
            graph("call 1000", "mov rdi, rax", "call 2000", "mov ebx, eax", "xor eax, eax", "ret"), 2))))
        assertNull(infer(sites = listOf(NativeReferenceParameters.CallSite(
            graph("call 1000", "mov rdi, rax", "call 2000", "ret"), 2))))
    }
}
