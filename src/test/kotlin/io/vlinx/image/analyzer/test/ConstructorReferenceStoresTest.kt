package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import org.junit.jupiter.api.Test
import kotlin.test.*

class ConstructorReferenceStoresTest {
    private val argument = Expr.Entry(Loc.Reg("rdi"), 8)
    private val heap = Expr.Entry(Loc.Reg("r14"), 8)
    private val types: Map<Loc, String> = mapOf(argument.loc to "Payload")
    private fun encode(value: Expr = argument, base: Expr = heap, shift: Long = 3): Expr =
        Expr.Trunc(Expr.Binary(BinOp.SHR, Expr.Binary(BinOp.SUB, value, base, 8), Expr.Const(shift, 8), 8), 4)

    @Test fun compressedReferenceParameterSurvivesRegisterAndStackCopies() {
        val source = SsaValue(1, Loc.Slot(16), 8, 1, 1).apply { def = argument }
        val encoded = SsaValue(2, Loc.Reg("rsi"), 8, 1, 2).apply { def = Expr.Ext(encode(Expr.Use(source)), false, 8) }
        assertEquals(argument.loc, Signatures.constructorStoredParameter(Expr.Trunc(Expr.Use(encoded), 4), 4, types))
    }

    @Test fun integerArithmeticCannotBecomeAReferenceAssignment() {
        for (type in listOf("long", "int", "?", "long?", "ref?"))
            assertNull(Signatures.constructorStoredParameter(encode(), 4, mapOf(argument.loc to type)))
        assertNull(Signatures.constructorStoredParameter(encode(), 4, emptyMap()))
    }

    @Test fun encodingRequiresTheHeapBaseShiftAndStorageWidth() {
        assertNull(Signatures.constructorStoredParameter(encode(base = Expr.Entry(Loc.Reg("r15"), 8)), 4, types))
        assertNull(Signatures.constructorStoredParameter(encode(shift = 4), 4, types))
        for (width in listOf(1, 2, 8)) assertNull(Signatures.constructorStoredParameter(encode(), width, types))
        assertNull(Signatures.constructorStoredParameter(Expr.Trunc(encode(), 2), 4, types))
        assertNull(Signatures.constructorStoredParameter(encode(Expr.Ext(Expr.Trunc(argument, 4), false, 8)), 4, types))
    }

    @Test fun conditionalNullDoesNotLoseItsCondition() {
        val condition = Expr.Cond(Cc.E, Expr.Flags(FlagKind.CMP, Expr.Const(1, 4), Expr.Const(2, 4), 4))
        assertNull(Signatures.constructorStoredParameter(Expr.Select(condition, encode(), Expr.Const(0, 4), 4), 4, types))
        assertNull(Signatures.constructorStoredParameter(Expr.Select(condition, Expr.Const(0, 4), encode(), 4), 4, types))
    }

    @Test fun copiedPrimitiveParametersRemainDirectAssignments() {
        assertEquals(argument.loc, Signatures.constructorStoredParameter(Expr.Trunc(argument, 4), 4, mapOf(argument.loc to "int")))
    }
}
