package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class RuntimeMainArgumentsTest {
    private fun stores(vararg code: String): Set<Long> {
        val instructions = code.mapIndexed { i, text -> NativeValueFlow.Instruction(i.toLong(), 1,
            text.substringBefore(' '), text.substringAfter(' ', "")) }.associateBy { it.address }
        return RuntimeMainArguments.normalStores(instructions, setOf(100L))
    }

    @Test fun parserReturnMustBeCompressedBeforeTheHeapSlotStore() {
        assertEquals(setOf(160L), stores("call 100", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + 160], eax", "ret"))
        assertEquals(setOf(264L), stores("call 100", "mov qword ptr [rsp + 16], rax", "mov rcx, qword ptr [rsp + 16]",
            "sub rcx, r14", "shr rcx, 3", "mov dword ptr [r14 + 264], ecx", "ret"))
        assertTrue(stores("call 100", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
        assertTrue(stores("call 100", "sub rax, r14", "shr rax, 2", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
    }

    @Test fun unrelatedResultsClobbersAndBranchesCannotProvideTheWitness() {
        assertTrue(stores("call 200", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
        assertTrue(stores("call 100", "call 200", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
        assertTrue(stores("call 100", "xor eax, eax", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
        assertTrue(stores("call 100", "jmp 2", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + 160], eax", "ret").isEmpty())
    }

    @Test fun widthIndexAndMultipleSlotEvidenceRemainDistinct() {
        assertTrue(stores("call 100", "sub rax, r14", "shr rax, 3", "mov qword ptr [r14 + 160], rax", "ret").isEmpty())
        assertTrue(stores("call 100", "sub rax, r14", "shr rax, 3", "mov dword ptr [r14 + rcx*4 + 160], eax", "ret").isEmpty())
        assertEquals(setOf(160L, 164L), stores("call 100", "sub rax, r14", "shr rax, 3",
            "mov dword ptr [r14 + 160], eax", "mov dword ptr [r14 + 164], eax", "ret"))
    }

    @Test fun onlyTheExactProvedDwordHeapReadMatches() {
        val heap = Expr.Entry(Loc.Reg("r14"), 8)
        val address = Expr.Binary(BinOp.ADD, heap, Expr.Const(160, 8), 8)
        val copy = SsaValue(1, Loc.Reg("rax"), 8, 0, 0).also { it.def = address }
        assertTrue(RuntimeMainArguments.reads(Expr.Load(Expr.Use(copy), 4), 160))
        assertFalse(RuntimeMainArguments.reads(Expr.Load(address, 8), 160))
        assertFalse(RuntimeMainArguments.reads(Expr.Load(address, 4), 164))
        assertFalse(RuntimeMainArguments.reads(Expr.Load(heap, 4), 0))
        assertFalse(RuntimeMainArguments.reads(Expr.Load(Expr.Binary(BinOp.ADD, address, Expr.Entry(Loc.Reg("rsi"), 8), 8), 4), 160))
        copy.def = Expr.Binary(BinOp.ADD, Expr.Use(copy), Expr.Const(0, 8), 8)
        assertFalse(RuntimeMainArguments.reads(Expr.Load(Expr.Use(copy), 4), 160))
    }
}
