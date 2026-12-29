package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.CoreSignature
import io.vlinx.image.analyzer.core.Expr
import io.vlinx.image.analyzer.core.Loc
import io.vlinx.image.analyzer.core.StackArguments
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class StackArgumentsTest {
    @Test fun incompleteStackWordsDoNotProveWideArguments() {
        val low = Expr.Const(0xcccccccdL, 4)
        val env = mapOf<Loc, Expr>(Loc.Slot(8) to low, Loc.Slot(12) to Expr.Const(0x4023ccccL, 4),
            Loc.Slot(80) to Expr.Const(0x4023cccccccccccdL, 8))
        assertNull(StackArguments.argument(env, Loc.Slot(8), "double"))
        assertNull(StackArguments.argument(env, Loc.Slot(8), "long"))
        assertEquals(low, StackArguments.argument(env, Loc.Slot(8), "int"))
        assertEquals(env[Loc.Slot(80)], StackArguments.argument(env, Loc.Slot(80), "double"))
        assertNull(StackArguments.argument(env, Loc.Slot(88), "double"))
    }

    private fun types(vararg code: String): List<String>? {
        val flow = NativeValueFlow.create(code.mapIndexed { i, text -> NativeValueFlow.Instruction(
            i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        return StackArguments.types(flow, 0x40)
    }

    @Test fun incomingSlotsExcludeLocalsAndReservedWord() {
        assertEquals(emptyList(), types("mov eax, dword ptr [rsp + 0x30]", "mov rax, qword ptr [rsp + 0x40]", "ret"))
        assertEquals(listOf("long?"), types("mov rax, qword ptr [rsp + 0x48]", "ret"))
        assertEquals(listOf("int", "long?"), types("mov eax, dword ptr [rsp + 0x48]", "mov rbx, qword ptr [rsp + 0x50]", "ret"))
        assertEquals(emptyList(), types("mov qword ptr [rsp + 0x48], rax", "ret"))
    }

    @Test fun floatingLoadsAndIntegerConversionsUseSourceRepresentation() {
        assertEquals(listOf("float", "double"), types("movss xmm0, dword ptr [rsp + 0x48]", "movsd xmm1, qword ptr [rsp + 0x50]", "ret"))
        assertEquals(listOf("int"), types("cvtsi2sd xmm0, dword ptr [rsp + 0x48]", "ret"))
        assertEquals(listOf("double"), types("cvttsd2si eax, qword ptr [rsp + 0x48]", "ret"))
    }

    @Test fun ambiguousLayoutsRemainUnsupported() {
        assertNull(types("mov rax, qword ptr [rsp + 0x50]", "ret"))
        assertNull(types("mov eax, dword ptr [rsp + 0x49]", "ret"))
        assertNull(types("mov eax, dword ptr [rsp + 0x48]", "movss xmm0, dword ptr [rsp + 0x48]", "ret"))
    }

    @Test fun callerAndCalleeMapBothRegisterBanksAndSharedStackInOrder() {
        val sig = CoreSignature("Example", "f", List(7) { "int" } + List(9) { "double" }, "void", true, true)
        val caller = sig.locations()
        val callee = sig.locations(0x48)
        assertEquals(Loc.Reg("r9"), caller[5].first)
        assertEquals(Loc.Slot(8), caller[6].first)
        assertEquals(Loc.Reg("xmm7"), caller[14].first)
        assertEquals(Loc.Slot(16), caller[15].first)
        assertEquals(Loc.Slot(0x48), callee[6].first)
        assertEquals(Loc.Slot(0x50), callee[15].first)
        assertEquals(caller.filter { it.first is Loc.Reg }, callee.filter { it.first is Loc.Reg })
    }
}
