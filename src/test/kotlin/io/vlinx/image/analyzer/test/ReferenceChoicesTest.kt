package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReferenceChoicesTest {
    private val a = SsaValue(1, Loc.Reg("rax"), 4, 0, 0)
    private val b = SsaValue(2, Loc.Reg("rcx"), 4, 0, 0)
    private val test = SsaValue(3, Loc.Reg("rdx"), 4, 0, 0)
    private val condition = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Use(test), Expr.Const(0, 4), 4))

    @Test fun selectedCopiesKeepBothAlternativesButNeverTheConditionAsAnOrigin() {
        val value = Expr.Ext(Expr.Select(condition, Expr.Use(a), Expr.Use(b), 4), false, 8)
        assertEquals(listOf(a, b), ReferenceChoices.sources(value))
        assertEquals(listOf(condition), ReferenceChoices.conditions(value))
    }

    @Test fun nestedConditionsRemainVisibleToReferenceUseValidation() {
        val inner = Expr.Cond(Cc.L, Expr.Flags(FlagKind.CMP, Expr.Use(a), Expr.Const(5, 4), 4))
        val value = Expr.Select(condition, Expr.Select(inner, Expr.Use(a), Expr.Const(0, 4), 4), Expr.Use(b), 4)
        assertEquals(listOf(a, b), ReferenceChoices.sources(value))
        assertEquals(listOf(condition, inner), ReferenceChoices.conditions(value))
    }

    @Test fun arithmeticAndNarrowTruncationAreNotReferenceCopies() {
        for (value in listOf(Expr.Trunc(Expr.Use(a), 2), Expr.Binary(BinOp.ADD, Expr.Use(a), Expr.Const(1, 4), 4))) {
            assertTrue(ReferenceChoices.sources(value).isEmpty())
        }
        assertEquals(listOf(a), ReferenceChoices.sources(Expr.Trunc(Expr.Ext(Expr.Use(a), false, 8), 4)))
    }
}
