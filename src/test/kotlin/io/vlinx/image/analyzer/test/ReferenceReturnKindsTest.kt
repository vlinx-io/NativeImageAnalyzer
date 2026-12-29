package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class ReferenceReturnKindsTest {
    private val string = Expr.Binary(BinOp.ADD, Expr.Entry(Loc.Reg("r14"), 8), Expr.Const(40, 8), 8)
    private fun known(e: Expr): String? = if (ExpressionRoots().resolve(e) == string) "java.lang.String" else null
    private fun result(vararg code: String): Expr {
        val flow = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        val graph = SsaBuilder(flow).build()
        assertTrue(graph.unsupported.isEmpty())
        return graph.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>()
            .single().env.getValue(Loc.Reg("rax"))
    }

    @Test fun imageReferenceAndOpaqueCallRemainUnknownAcrossPhiAndSpill() {
        val value = result("test edi, edi", "je 4", "call 100", "jmp 5", "lea rax, [r14 + 40]",
            "sub rsp, 24", "mov qword ptr [rsp + 8], rax", "call 200",
            "mov rax, qword ptr [rsp + 8]", "add rsp, 24", "ret")
        assertEquals("long", Signatures.classify(value, hashSetOf()))
        assertNull(Signatures.classifyReturnValue(value, ::known))
    }

    @Test fun referenceEvidenceDoesNotInventTheTypeOfUnknownAlternatives() {
        val condition = Expr.Const(1, 1)
        for (other in listOf<Expr>(Expr.Entry(Loc.Reg("rsi"), 8), Expr.Const(1L shl 40, 8))) {
            assertNull(Signatures.classifyReturnValue(Expr.Select(condition, string, other, 8), ::known))
            assertNull(Signatures.classifyReturnValue(Expr.Select(condition, other, string, 8), ::known))
        }
        assertEquals("java.lang.String", Signatures.classifyReturnValue(string, ::known))
    }

    @Test fun scalarReturnsAndUnknownCallsKeepTheirExistingKinds() {
        assertEquals("long", Signatures.classifyReturnValue(Expr.Const(1L shl 40, 8), ::known))
        assertEquals("int", Signatures.classifyReturnValue(Expr.Ext(Expr.Const(3, 4), false, 8), ::known))
        assertEquals("any", Signatures.classifyReturnValue(result("call 100", "ret"), ::known))
        assertEquals("void", Signatures.classifyReturnValue(Expr.Entry(Loc.Reg("rax"), 8), ::known))
    }
}
