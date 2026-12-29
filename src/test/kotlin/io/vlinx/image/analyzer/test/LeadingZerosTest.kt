package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class LeadingZerosTest {
    @Test fun zeroSignBitAndEverySingleBitMatchAnIndependentScan() {
        val random = java.util.Random(20261029)
        val values = listOf(0L, -1L, Long.MIN_VALUE, Long.MAX_VALUE) +
            (0..63).flatMap { listOf(1L shl it, (1L shl it) - 1) } + List(256) { random.nextLong() }
        for (w in listOf(4, 8)) for (alias in listOf(false, true)) {
            val dest = if (w == 4) "eax" else "rax"
            val src = if (alias) dest else if (w == 4) "ecx" else "rcx"
            val effects = X86Semantics.effects(X86Semantics.Insn(0, 1, "lzcnt", "$dest, $src"))
            val result = effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Reg("rax") }.value
            for (value in values) {
                var expected = 0
                for (bit in w * 8 - 1 downTo 0) {
                    if ((value ushr bit) and 1L != 0L) break
                    expected++
                }
                val actual = SsaBuilder.simplify(SsaBuilder.rewrite(result) {
                    if (it is Expr.Read) Expr.Const(value, 8) else null
                })
                assertEquals(Expr.Const(expected.toLong(), 8), actual, "$w/$alias/$value")
            }
        }
    }

    @Test fun memoryWidthIsExactAndFlagsCannotReuseEarlierComparison() {
        for (w in listOf(4, 8)) {
            val dest = if (w == 4) "eax" else "rax"
            val mem = if (w == 4) "dword" else "qword"
            val effects = X86Semantics.effects(X86Semantics.Insn(0, 1, "lzcnt", "$dest, $mem ptr [rdi+8]"))
            val result = effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Reg("rax") }.value
            val unary = assertIs<Expr.Unary>(if (w == 4) assertIs<Expr.Ext>(result).a else result)
            assertEquals(w, assertIs<Expr.Load>(unary.a).width)
            assertIs<Expr.Unknown>(effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Flags }.value)
        }
    }

    @Test fun unsupportedFormsAndBsrAreNotGuessed() {
        for (operands in listOf("ax, cx", "al, cl", "rax, ecx", "eax, rcx", "eax, 0", "dword ptr [rdi], eax"))
            assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 1, "lzcnt", operands)).single())
        assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 1, "bsr", "rax, rcx")).single())
    }
}
