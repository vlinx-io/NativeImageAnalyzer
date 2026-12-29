package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class Aarch64SemanticsTest {
    private fun armSsa(vararg insns: Pair<String, String>): SsaFunction {
        val list = insns.mapIndexed { i, (op, ops) ->
            NativeValueFlow.Instruction(i * 4L, 4, op, ops, arm64 = true)
        }
        val flow = NativeValueFlow.create(list, entryArguments = true, abi = TargetAbi.DARWIN_AARCH64)
            ?: error("Failed to build ARM64 NativeValueFlow")
        return TargetAbi.withAbi(TargetAbi.DARWIN_AARCH64) { SsaBuilder(flow).build() }
    }

    @Test fun movzMovkAndCompressedRefDecodeFoldToHeapAffineAddress() {
        val ssa = armSsa(
            "movz" to "w1, #0xcf48",
            "movk" to "w1, #0x2, lsl #16",
            "add" to "x0, x27, x1, lsl #3",
            "ret" to ""
        )
        assertTrue(ssa.unsupported.isEmpty(), ssa.unsupported.toString())
        assertEquals(TargetAbi.DARWIN_AARCH64, ssa.abi)
        val ret = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>().single()
        val res = ret.env.getValue(Loc.Reg("x0"))
        assertEquals(1L to (0x2cf48L shl 3), HeapAffineValues.of(res))
    }

    @Test fun thirtyTwoBitWritesZeroExtendAndWzrIsZero() {
        val ssa = armSsa(
            "orr" to "w0, wzr, #1",
            "add" to "w0, w0, #41",
            "ret" to ""
        )
        assertTrue(ssa.unsupported.isEmpty(), ssa.unsupported.toString())
        val ret = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>().single()
        assertEquals(0L to 42L, HeapAffineValues.of(ret.env.getValue(Loc.Reg("x0"))))
    }

    @Test fun cbnzAndTbnzLowerToDirectConditionalBranches() {
        val ssa = armSsa(
            "cbz" to "w0, #0x10",
            "tbnz" to "w1, #0x1f, #0x10",
            "movz" to "w0, #7",
            "ret" to "",
            "movn" to "w0, #0",
            "ret" to ""
        )
        assertTrue(ssa.unsupported.isEmpty(), ssa.unsupported.toString())
        val branches = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Branch>()
        assertEquals(2, branches.size)
        val cbzCond = assertIs<Expr.Cond>(branches[0].cond)
        assertEquals(Cc.E, cbzCond.cc)
        val tbnzCond = assertIs<Expr.Cond>(branches[1].cond)
        assertEquals(Cc.NE, tbnzCond.cc)
        val tbnzFlags = assertIs<Expr.Flags>(tbnzCond.flags)
        assertEquals(FlagKind.TEST, tbnzFlags.kind)
        assertEquals(Expr.Const(1L shl 31, 4), SsaBuilder.simplify(tbnzFlags.b))
    }

    @Test fun fcmpEmitsArmFcmpFlagKindAndFmovKeepsScalarWidthInExt16() {
        val ssa = armSsa(
            "fmov" to "d0, #10.00000000",
            "fcmp" to "d0, d1",
            "b.lo" to "#0x14",
            "fmov" to "d0, #0.50000000",
            "ret" to "",
            "fsqrt" to "d0, d1",
            "ret" to ""
        )
        assertTrue(ssa.unsupported.isEmpty(), ssa.unsupported.toString())
        val branch = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Branch>().single()
        val cond = assertIs<Expr.Cond>(branch.cond)
        assertEquals(Cc.B, cond.cc)
        val flagsDef = assertIs<Expr.Use>(cond.flags).value.def
        val flags = assertIs<Expr.Flags>(flagsDef)
        assertEquals(FlagKind.ARM_FCMP, flags.kind)
        assertEquals(8, flags.operandWidth)

        // Verify scalar double fmov constant retains 8-byte width inside zext16
        val firstDef = ssa.blocks[0L]!!.stmts.filterIsInstance<Stmt.Assign>().first().value.def
        val ext = assertIs<Expr.Ext>(firstDef)
        assertEquals(16, ext.width)
        assertFalse(ext.signed)
        val bits = assertIs<Expr.Const>(ext.a)
        assertEquals(8, bits.width)
        assertEquals(java.lang.Double.doubleToRawLongBits(10.0), bits.value)
    }

    @Test fun ldpStpAndPrePostIndexMemoryEffectsAreModeled() {
        val effects = Aarch64Semantics.effects(X86Semantics.Insn(0, 4, "ldp", "x4, x3, [x28, #0x20]"))
        val writes = effects.filterIsInstance<Effect.Write>()
        assertEquals(2, writes.size)
        assertEquals(Loc.Reg("x4"), writes[0].loc)
        assertEquals(Loc.Reg("x3"), writes[1].loc)
        val load0 = assertIs<Expr.Load>(writes[0].value)
        val load1 = assertIs<Expr.Load>(writes[1].value)
        assertEquals(8, load0.width)
        assertEquals(8, load1.width)

        val stackPair = Aarch64Semantics.effects(X86Semantics.Insn(4, 4, "stp", "x1, x2, [sp, #0x20]"))
        val slotWrites = stackPair.filterIsInstance<Effect.Write>()
        assertEquals(listOf(Loc.Slot(0x20L), Loc.Slot(0x28L)), slotWrites.map { it.loc })
    }

    @Test fun sdivMsubUbfxCselAndLseAtomicsAreSupported() {
        val insns = listOf(
            X86Semantics.Insn(0, 4, "sdiv", "w0, w1, w2"),
            X86Semantics.Insn(4, 4, "msub", "w3, w0, w2, w1"),
            X86Semantics.Insn(8, 4, "ubfx", "x4, x0, #5, #27"),
            X86Semantics.Insn(12, 4, "csel", "w5, w0, w3, eq"),
            X86Semantics.Insn(16, 4, "casal", "w0, w1, [x2]"),
            X86Semantics.Insn(20, 4, "ldaddal", "w1, w0, [x2]"),
            X86Semantics.Insn(24, 4, "stlr", "w0, [x8]"),
            X86Semantics.Insn(28, 4, "ldar", "w1, [x8]")
        )
        for (insn in insns) {
            val effs = Aarch64Semantics.effects(insn)
            assertTrue(effs.none { it is Effect.Unsupported }, "Unexpected unsupported on ${insn.mnemonic} ${insn.operands}: $effs")
        }
    }

    @Test fun ccOfAarch64MapsAllStandardConditionCodes() {
        assertEquals(Cc.E, Cc.ofAarch64("eq"))
        assertEquals(Cc.NE, Cc.ofAarch64("ne"))
        assertEquals(Cc.AE, Cc.ofAarch64("hs"))
        assertEquals(Cc.AE, Cc.ofAarch64("cs"))
        assertEquals(Cc.B, Cc.ofAarch64("lo"))
        assertEquals(Cc.B, Cc.ofAarch64("cc"))
        assertEquals(Cc.A, Cc.ofAarch64("hi"))
        assertEquals(Cc.BE, Cc.ofAarch64("ls"))
        assertEquals(Cc.GE, Cc.ofAarch64("ge"))
        assertEquals(Cc.L, Cc.ofAarch64("lt"))
        assertEquals(Cc.G, Cc.ofAarch64("gt"))
        assertEquals(Cc.LE, Cc.ofAarch64("le"))
        assertEquals(Cc.S, Cc.ofAarch64("mi"))
        assertEquals(Cc.NS, Cc.ofAarch64("pl"))
        assertEquals(Cc.O, Cc.ofAarch64("vs"))
        assertEquals(Cc.NO, Cc.ofAarch64("vc"))
    }
}
