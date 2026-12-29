package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class CoreSsaTest {
    @Test fun andNotPreservesOperandOrderAliasingAndDwordZeroExtension() {
        fun mask(w: Int) = if (w == 8) -1L else 0xffffffffL
        fun eval(e: Expr, a: Long, b: Long): Long = when (e) {
            is Expr.Read -> if (e.loc == Loc.Reg("rcx")) a else if (e.loc == Loc.Reg("rdx")) b else error("$e")
            is Expr.Trunc -> eval(e.a, a, b) and mask(e.width)
            is Expr.Ext -> eval(e.a, a, b) and mask(e.a.width)
            is Expr.Unary -> { assertEquals(UnOp.NOT, e.op); eval(e.a, a, b).inv() and mask(e.width) }
            is Expr.Binary -> { assertEquals(BinOp.AND, e.op); eval(e.a, a, b) and eval(e.b, a, b) }
            else -> error("$e")
        }
        val values = listOf(0L, -1L, 1L, Long.MIN_VALUE, 0x12345678abcdef01L)
        for (w in listOf(4, 8)) for (dest in if (w == 4) listOf("eax", "ecx", "edx") else listOf("rax", "rcx", "rdx")) {
            val srcs = if (w == 4) "ecx, edx" else "rcx, rdx"
            val effects = X86Semantics.effects(X86Semantics.Insn(0, 1, "andn", "$dest, $srcs"))
            val result = effects.filterIsInstance<Effect.Write>().single { it.loc != Loc.Flags }.value
            for (a in values) for (b in values) assertEquals(a.inv() and b and mask(w), eval(result, a, b))
        }
    }

    @Test fun andNotSupportsMemoryAndDoesNotReuseStaleFlags() {
        val f = ssa("cmp esi, edi", "andn eax, ecx, dword ptr [rdi+8]", "je 4", "ret", "ret")
        assertTrue(f.unsupported.isEmpty(), f.unsupported.toString())
        val branch = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Branch>().single()
        val flags = assertIs<Expr.Use>(assertIs<Expr.Cond>(branch.cond).flags).value
        assertIs<Expr.Unknown>(flags.def)
        val result = assertIs<Expr.Binary>(assertIs<Expr.Ext>(assignAt(f, 1).def).a)
        assertIs<Expr.Load>(result.b)
        for (reg in listOf("al", "ax"))
            assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 1, "andn", "$reg, $reg, $reg")).single())
    }

    @Test fun binaryProvenCallPreservationKeepsRegisterIdentity() {
        val code = listOf(
            NativeValueFlow.Instruction(0, 1, "mov", "rcx, 9"),
            NativeValueFlow.Instruction(1, 1, "call", "0x100"),
            NativeValueFlow.Instruction(2, 1, "mov", "rax, rcx"),
            NativeValueFlow.Instruction(3, 1, "ret", "")
        )
        fun result(preserved: Set<String>): Expr {
            val flow = NativeValueFlow.create(code, preservedCalls = mapOf(1L to preserved))!!
            val graph = SsaBuilder(flow).build()
            val ret = graph.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>().single()
            return ExpressionRoots().resolve(ret.env.getValue(Loc.Reg("rax")))
        }
        assertEquals(Expr.Const(9, 8), result(setOf("rcx")))
        assertIs<Expr.Unknown>(result(emptySet()))
        assertIs<Expr.Unknown>(result(setOf("rdx")))
    }

    @Test fun lowestBitOperationsUseSourceWidthAndZeroExtendDwordResult() {
        fun mask(width: Int) = if (width == 8) -1L else (1L shl (width * 8)) - 1
        fun evaluate(e: Expr): Long = when (e) {
            is Expr.Const -> e.value
            is Expr.Trunc -> evaluate(e.a) and mask(e.width)
            is Expr.Ext -> { assertFalse(e.signed); evaluate(e.a) and mask(e.a.width) }
            is Expr.Unary -> { assertEquals(UnOp.NEG, e.op); -evaluate(e.a) and mask(e.width) }
            is Expr.Binary -> when (e.op) {
                BinOp.AND -> evaluate(e.a) and evaluate(e.b) and mask(e.width)
                BinOp.SUB -> (evaluate(e.a) - evaluate(e.b)) and mask(e.width)
                else -> error("Unexpected binary operation ${e.op}")
            }
            else -> error("Unexpected expression $e")
        }
        for (op in listOf("blsi", "blsr")) for (width in listOf(4, 8)) {
            val dst = if (width == 4) "eax" else "rax"
            val src = if (width == 4) "ecx" else "rcx"
            val effects = X86Semantics.effects(X86Semantics.Insn(0, 1, op, "$dst, $src"))
            val write = effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Reg("rax") }
            for (value in listOf(0L, 1L, -1L, 12L, Int.MIN_VALUE.toLong(), Long.MIN_VALUE, 0x1234567800000000L)) {
                val expr = SsaBuilder.rewrite(write.value) { e ->
                    if (e is Expr.Read && e.loc == Loc.Reg("rcx")) Expr.Const(value, 8) else null
                }
                val expected = if (op == "blsr") {
                    if (width == 4) (value.toInt() and (value.toInt() - 1)).toLong() and 0xffffffffL
                    else value and (value - 1)
                } else if (width == 4) Integer.lowestOneBit(value.toInt()).toLong() and 0xffffffffL
                    else java.lang.Long.lowestOneBit(value)
                assertEquals(expected, evaluate(expr), "$op/$width/$value")
            }
            assertIs<Expr.Unknown>(effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Flags }.value)
        }
        for (op in listOf("blsi", "blsr")) for (reg in listOf("al", "ax"))
            assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 1, op, "$reg, $reg")).single())
    }

    @Test fun copiedParametersAreNotVoidReturns() {
        fun result(vararg code: String): String? {
            val f = ssa(*code)
            val ret = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Return>().single()
            return Signatures.classify(ret.env.getValue(Loc.Reg("rax")), HashSet())
        }
        assertEquals("void", result("ret"))
        assertEquals("any", result("mov rax, rdi", "ret"))
        assertEquals("any", result("mov rbx, rsi", "mov rax, rbx", "ret"))
        assertEquals("int", result("mov eax, esi", "ret"))
    }

    @Test fun rotationsMatchJavaForBothWidthsAndMaskedCounts() {
        for (width in listOf(4, 8)) for (op in listOf("rol", "ror")) {
            val reg = if (width == 4) "eax" else "rax"
            for (value in listOf(0L, 1L, -1L, Long.MIN_VALUE, 0x12345678abcdef01L)) {
                for (count in listOf(0, 1, 7, 31, 32, 63, 64, 127, 255)) {
                    for (operand in listOf(count.toString(), "cl")) {
                        val effects = X86Semantics.effects(X86Semantics.Insn(0, 1, op, "$reg, $operand"))
                        val write = effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Reg("rax") }
                        val substituted = SsaBuilder.rewrite(write.value) { e ->
                            if (e is Expr.Read) when (e.loc) {
                                Loc.Reg("rax") -> Expr.Const(value, 8)
                                Loc.Reg("rcx") -> Expr.Const(count.toLong(), 8)
                                else -> null
                            } else null
                        }
                        val expected = if (width == 4) {
                            (if (op == "rol") Integer.rotateLeft(value.toInt(), count) else Integer.rotateRight(value.toInt(), count)).toLong() and 0xffffffffL
                        } else if (op == "rol") java.lang.Long.rotateLeft(value, count) else java.lang.Long.rotateRight(value, count)
                        assertEquals(Expr.Const(expected, 8), SsaBuilder.simplify(substituted), "$op/$width/$value/$count/$operand")
                        assertIs<Expr.Unknown>(effects.filterIsInstance<Effect.Write>().single { it.loc == Loc.Flags }.value)
                    }
                }
            }
        }
        for (reg in listOf("al", "ax")) assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 1, "rol", "$reg, 1")).single())
    }

    private fun ssa(vararg code: String): SsaFunction {
        val graph = NativeValueFlow.create(code.mapIndexed { n, text ->
            NativeValueFlow.Instruction(n.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', "")) })!!
        return SsaBuilder(graph).build()
    }

    private fun assignAt(f: SsaFunction, address: Long): SsaValue =
        f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Assign>().first { it.address == address && it.value.loc != Loc.Flags }.value

    @Test fun thirtyTwoBitWriteZeroExtendsAndReadTruncates() {
        val f = ssa("mov eax, 5", "mov ecx, eax", "ret")
        assertEquals(Expr.Const(5, 8), assignAt(f, 0).def)
        // ecx = zext(trunc4(v0)) —— 读 32 位是截断，写 32 位是零扩展
        val def = assertIs<Expr.Ext>(assignAt(f, 1).def)
        assertFalse(def.signed)
        assertEquals(4, def.a.width)
    }

    @Test fun joinGetsPhiInsteadOfOnePathsValue() {
        // if (edi == 0) eax = 1 else eax = 2; return eax
        val f = ssa("test edi, edi", "je 4", "mov eax, 2", "jmp 5", "mov eax, 1", "ret")
        val join = f.blocks.getValue(5)
        val phi = join.phis.single { it.loc == Loc.Reg("rax") }
        assertEquals(2, phi.phiInputs!!.size)
        val ret = join.stmts.last() as Stmt.Return
        assertEquals(Expr.Use(phi), ret.env[Loc.Reg("rax")])
    }

    @Test fun loopCarriedValueIsAPhiAtTheHeader() {
        // ecx = 0; loop: ecx += 1; if (ecx < 10) goto loop
        val f = ssa("mov ecx, 0", "add ecx, 1", "cmp ecx, 10", "jl 1", "ret")
        val header = f.blocks.getValue(1)
        val phi = header.phis.single { it.loc == Loc.Reg("rcx") }
        assertEquals(setOf(0L, 1L), phi.phiInputs!!.keys)
        val add = assignAt(f, 1)
        assertTrue(add.def.toString().contains(phi.name))
    }

    @Test fun branchConditionReadsTheCompareThatReachesIt() {
        val f = ssa("cmp edi, 3", "mov eax, 1", "jl 4", "ret", "ret")
        val branch = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Branch>().single()
        val cond = assertIs<Expr.Cond>(branch.cond)
        assertEquals(Cc.L, cond.cc)
        val flags = assertIs<SsaValue>((cond.flags as Expr.Use).value).def
        assertIs<Expr.Flags>(flags)
        assertEquals(FlagKind.CMP, flags.kind)
    }

    @Test fun setccAndCmovBecomeConditionalValues() {
        val f = ssa("cmp edi, 0", "setl al", "movzx eax, al", "mov ecx, 7", "cmovge ecx, esi", "ret")
        assertIs<Expr.Insert>(assignAt(f, 1).def)
        assertIs<Expr.Select>((assignAt(f, 4).def as Expr.Ext).a)
    }

    @Test fun callClobbersRegistersAndRecordsItsEnvironment() {
        val f = ssa("mov edi, 3", "mov ebx, 9", "call 100", "mov ecx, eax", "mov edx, ebx", "ret")
        val call = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().single()
        assertTrue(call.site.env[Loc.Reg("rdi")].toString().startsWith("v"))
        val afterEax = assignAt(f, 3).def.toString()
        assertTrue(afterEax.contains("v"), afterEax)
        val clobbered = f.values.single { it.address == 2L && it.loc == Loc.Reg("rbx") }
        assertIs<Expr.Unknown>(clobbered.def)
    }

    @Test fun stackSlotsAreSsaLocations() {
        val f = ssa("mov dword ptr [rsp + 0x10], edi", "mov eax, dword ptr [rsp + 0x10]", "ret")
        val load = assignAt(f, 1).def.toString()
        assertTrue(load.contains("v0"), load)
    }

    @Test fun callSnapshotsKeepStackArgumentsBeyondEightWords() {
        val f = ssa("mov qword ptr [rsp + 0x40], rdi", "mov dword ptr [rsp + 0x98], esi", "call 100", "ret")
        assertTrue(f.unsupported.isEmpty(), f.unsupported.toString())
        val call = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().single().site
        assertEquals(Expr.Use(assignAt(f, 0)), call.env[Loc.Slot(0x40)])
        assertEquals(Expr.Use(assignAt(f, 1)), call.env[Loc.Slot(0x98)])
        assertEquals(8, call.env.getValue(Loc.Slot(0x40)).width)
        assertEquals(4, call.env.getValue(Loc.Slot(0x98)).width)
    }

    @Test fun narrowStackLoadsTruncateBeforeTheirSignedOrUnsignedExtension() {
        for ((width, size) in listOf(1 to "byte", 2 to "word")) for (op in listOf("movsx", "movzx")) {
            val f = ssa("mov dword ptr [rsp + 0x10], edi", "$op rax, $size ptr [rsp + 0x10]", "ret")
            assertTrue(f.unsupported.isEmpty(), f.unsupported.toString())
            val extension = assertIs<Expr.Ext>(assignAt(f, 1).def)
            assertEquals(op == "movsx", extension.signed)
            assertEquals(8, extension.width)
            val low = assertIs<Expr.Trunc>(extension.a)
            assertEquals(width, low.width)
            assertEquals(assignAt(f, 0), assertIs<Expr.Use>(low.a).value)
        }
    }

    @Test fun widerStackLoadsStillRejectMissingStoredBytes() {
        val f = ssa("mov dword ptr [rsp + 0x10], edi", "mov rax, qword ptr [rsp + 0x10]", "ret")
        assertTrue(f.unsupported.any { it.contains("read as 8 but holds 4") })
    }

    @Test fun vectorStackSpillsRestoreTheScalarAcrossRegisterOverwrite() {
        fun scalar(e: Expr): Expr = when (e) {
            is Expr.Use -> e.value.def?.let(::scalar) ?: e
            is Expr.Trunc -> scalar(e.a)
            is Expr.Insert -> scalar(e.b)
            else -> e
        }
        for ((reg, memory, width) in listOf(Triple("xmm0", "xmmword", 16), Triple("ymm0", "ymmword", 32))) {
            val f = ssa("vmovss xmm0, dword ptr [rdi]",
                "vmovdqu $memory ptr [rsp + 0x90], $reg",
                "vmovss xmm0, dword ptr [rsi]",
                "vmovdqu $reg, $memory ptr [rsp + 0x90]",
                "vmovss dword ptr [rdx], xmm0", "ret")
            assertTrue(f.unsupported.isEmpty(), f.unsupported.toString())
            assertEquals(width, assignAt(f, 1).width)
            val store = f.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Store>().single()
            assertEquals(scalar(assignAt(f, 0).def!!), scalar(store.value))
            assertNotEquals(scalar(assignAt(f, 2).def!!), scalar(store.value))
        }
    }

    @Test fun unknownInstructionIsReported() {
        val e = X86Semantics.effects(X86Semantics.Insn(0, 1, "cpuid", ""))
        assertIs<Effect.Unsupported>(e.single())
    }

    @Test fun unsignedDivisionRequiresAProvenZeroHighDividend() {
        for ((low, high, divisor) in listOf(Triple("eax", "edx", "ecx"), Triple("rax", "rdx", "rcx"))) {
            assertTrue(ssa("mov $low, -1", "xor $high, $high", "mov $divisor, 2", "div $divisor", "ret").unsupported.isEmpty())
            // 高半部不是零时，单宽 Java 运算不能表示硬件的双宽被除数和商溢出。
            assertTrue(ssa("mov $low, -1", "mov $high, 1", "mov $divisor, 2", "div $divisor", "ret").unsupported.any { "high dividend" in it })
            assertTrue(ssa("mov $low, -1", "mov $divisor, 2", "div $divisor", "ret").unsupported.any { "high dividend" in it })
        }
    }

    @Test fun packedIntegerEqualityIsConstantOnlyForTheSameSource() {
        for ((op, operands, width) in listOf(Triple("pcmpeqd", "xmm0, xmm0", 16),
                Triple("vpcmpeqd", "xmm2, xmm0, xmm0", 16), Triple("vpcmpeqd", "ymm2, ymm0, ymm0", 32))) {
            val effects = X86Semantics.effects(X86Semantics.Insn(0, 4, op, operands))
            assertEquals(Expr.Const(-1, width), assertIs<Effect.Write>(effects.single()).value)
        }
        assertIs<Effect.Unsupported>(X86Semantics.effects(X86Semantics.Insn(0, 4, "vpcmpeqd", "ymm0, ymm1, ymm2")).single())
    }

    @Test fun constructorWideArgumentsKeepIntegerAndReferenceEvidenceDistinct() {
        assertEquals("long", Signatures.constructorParamType("long?", "long"))
        assertEquals("long", Signatures.constructorParamType("long?", "int"))
        assertEquals("java.lang.String", Signatures.constructorParamType("long?", "java.lang.String"))
        assertEquals("?", Signatures.constructorParamType("long?", null))
        assertEquals("?", Signatures.constructorParamType("long?", "double"))
        assertEquals("?", Signatures.constructorParamType("?", "long"))
    }

    @Test fun constructorArrayShapedLoadsUseReferenceEvidence() {
        for (type in listOf("int[][]", "boolean[][]", "java.lang.String[]", "example.Holder"))
            assertEquals(type, Signatures.constructorParamType("int[]", type))
        assertEquals("int[]", Signatures.constructorParamType("int[]", "int[]"))
        assertEquals("int[]", Signatures.constructorParamType("int[]", null))
        assertEquals("int[]", Signatures.constructorParamType("int[]", "int"))
        assertEquals("float[]", Signatures.constructorParamType("float[]", "java.lang.String[]"))
    }
}
