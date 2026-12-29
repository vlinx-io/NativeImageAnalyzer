package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.CoreSignature
import io.vlinx.image.analyzer.core.Loc
import io.vlinx.image.analyzer.core.NativeParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeParametersTest {
    private fun flow(vararg code: String) = NativeValueFlow.create(code.mapIndexed { i, text ->
        NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!

    @Test fun optimizedAwayLeadingAndMiddleRegistersDoNotBecomeParameters() {
        val entries = linkedMapOf("rsi" to "int", "rcx" to "long", "xmm1" to "double")
        val native = NativeParameters.locations(flow("ret"), entries, null)!!
        val sig = CoreSignature("AnyOwner", "anyMethod", native.map { it.second }, "void", true, true,
            nativeLocations = native.map { it.first })
        assertEquals(listOf(Loc.Reg("rsi") to "int", Loc.Reg("rcx") to "long", Loc.Reg("xmm1") to "double"), sig.locations())
        assertEquals(sig.locations(), sig.locations(0x48))
        val caller = mapOf<Loc, String>(Loc.Reg("rdi") to "unused", Loc.Reg("rsi") to "number",
            Loc.Reg("rdx") to "unused2", Loc.Reg("rcx") to "wide", Loc.Reg("xmm1") to "fraction")
        assertEquals(listOf("number", "wide", "fraction"), sig.locations().map { caller[it.first] })
    }

    @Test fun mixedRegistersAndStackKeepTheProvedDeclarationOrder() {
        val graph = flow("sub rsp, 32", "mov eax, dword ptr [rsp + 48]",
            "movsd xmm2, qword ptr [rsp + 56]", "add rsp, 32", "ret")
        val entries = linkedMapOf("rsi" to "long", "xmm0" to "float",
            "dword ptr [rsp + 48]" to "int", "qword ptr [rsp + 56]" to "double")
        val native = NativeParameters.locations(graph, entries, 40)!!
        val sig = CoreSignature("Other", "f", native.map { it.second }, "void", true, true,
            nativeLocations = native.map { it.first })
        assertEquals(listOf(Loc.Reg("rsi"), Loc.Reg("xmm0"), Loc.Slot(8), Loc.Slot(16)), sig.locations().map { it.first })
        assertEquals(listOf(Loc.Reg("rsi"), Loc.Reg("xmm0"), Loc.Slot(48), Loc.Slot(56)), sig.locations(48).map { it.first })
        assertNull(NativeParameters.locations(graph, entries, 32))
        assertNull(NativeParameters.locations(graph, entries, null))
    }

    @Test fun unprovedReferenceAndRegisterBankClaimsAreRejected() {
        val graph = flow("ret")
        for (entry in listOf("rdi" to "java.lang.String", "rdi" to "?", "rdi" to "double",
            "xmm0" to "int", "xmm8" to "double", "rax" to "long"))
            assertNull(NativeParameters.locations(graph, mapOf(entry), null), entry.toString())
        assertNull(NativeParameters.locations(graph, mapOf("qword ptr [rsp + 48]" to "double"), 40))
        assertEquals(emptyList(), NativeParameters.locations(graph, emptyMap(), null))
    }
}
