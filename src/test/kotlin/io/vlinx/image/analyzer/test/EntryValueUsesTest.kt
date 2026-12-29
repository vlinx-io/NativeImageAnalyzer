package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class EntryValueUsesTest {
    private fun graph(vararg code: String): SsaFunction {
        val flow = NativeValueFlow.create(code.mapIndexed { i, text ->
            NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
        })!!
        return SsaBuilder(flow).build()
    }
    private val rsi = Loc.Reg("rsi")
    private fun live(f: SsaFunction, returns: Set<Loc> = emptySet(), known: Boolean = true) =
        EntryValueUses.live(f, { if (known) listOf(Loc.Reg("rdi")) else null }, returns)!!

    @Test fun aSavedAndReloadedRegisterWithNoConsumerIsNotAnInput() {
        val f = graph("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "mov rdi, r14", "call 100",
            "mov rsi, qword ptr [rsp + 8]", "add rsp, 24", "ret")
        assertFalse(rsi in live(f))
        assertTrue(rsi in live(f, known = false)) // unproved callee may read the saved slot
    }

    @Test fun writesBranchesAndDereferencesRetainSavedArguments() {
        val prefix = arrayOf("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "mov rdi, r14", "call 100", "mov rsi, qword ptr [rsp + 8]")
        assertTrue(rsi in live(graph(*prefix, "mov dword ptr [rsi + 4], 7", "add rsp, 24", "ret")))
        assertTrue(rsi in live(graph(*prefix, "mov eax, dword ptr [rsi + 4]", "xor eax, eax", "add rsp, 24", "ret")))
        assertTrue(rsi in live(graph(*prefix, "test esi, esi", "je 8", "nop", "add rsp, 24", "ret")))
    }

    @Test fun forwardedCallArgumentsAndActualReturnsRemainUses() {
        val f = graph("sub rsp, 24", "mov qword ptr [rsp + 8], rsi", "mov rdi, r14", "call 100",
            "mov rdi, qword ptr [rsp + 8]", "call 100", "add rsp, 24", "ret")
        assertTrue(rsi in live(f))
        val returned = graph("mov rax, rsi", "ret")
        assertFalse(rsi in live(returned))
        assertTrue(rsi in live(returned, setOf(Loc.Reg("rax"))))
    }

    @Test fun aKnownCallMustHaveEveryProvedInputInItsEnvironment() {
        val f = graph("call 100", "ret")
        assertNull(EntryValueUses.live(f, { listOf(Loc.Slot(9876)) }, emptySet()))
    }

    @Test fun unsupportedInstructionsAndUnusedDivisionCannotLoseInputs() {
        val b = SsaBlock(0, emptyList())
        val v = SsaValue(1, Loc.Reg("rax"), 4, 0, 0).also {
            it.def = Expr.Binary(BinOp.SDIV, Expr.Const(7, 4), Expr.Entry(rsi, 4), 4)
        }
        b.stmts.add(Stmt.Assign(v))
        assertTrue(rsi in live(SsaFunction(0,mapOf(0L to b),listOf(v),emptyList())))
        assertNull(EntryValueUses.live(SsaFunction(0,mapOf(0L to b),listOf(v),listOf("unmodeled")), {null}, emptySet()))
    }
}
