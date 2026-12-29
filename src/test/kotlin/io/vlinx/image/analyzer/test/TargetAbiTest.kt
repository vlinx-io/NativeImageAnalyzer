package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.core.*
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class TargetAbiTest {
    @Test fun linuxWindowsAndDarwinConstantsMatchSvmContracts() {
        val x64 = TargetAbi.LINUX_AMD64
        assertFalse(x64.isAarch64)
        assertEquals("r14", x64.heapBaseReg)
        assertEquals("r15", x64.threadReg)
        assertEquals("rsp", x64.stackPtrReg)
        assertEquals("rax", x64.intReturnReg)
        assertEquals("xmm0", x64.fpReturnReg)
        assertEquals(listOf("rdi", "rsi", "rdx", "rcx", "r8", "r9"), x64.javaIntParams)
        assertEquals((0..7).map { "xmm$it" }, x64.javaFpParams)
        assertEquals(5, x64.defaultCallInsnSize)
        assertEquals(8L, x64.defaultStackParamBase)
        assertEquals(16L, x64.incomingStackParamBase)
        assertSame(X86Semantics, x64.semantics())

        val win = TargetAbi.WINDOWS_AMD64
        assertFalse(win.isAarch64)
        assertEquals(listOf("rdx", "r8", "r9", "rdi", "rsi", "rcx"), win.javaIntParams)
        assertEquals(listOf("xmm0", "xmm1", "xmm2", "xmm3"), win.javaFpParams)
        assertEquals(listOf("rcx", "rdx", "r8", "r9"), win.nativeIntParams)
        assertEquals("r14", win.heapBaseReg)
        assertEquals("r15", win.threadReg)
        assertEquals("rax", win.intReturnReg)
        assertEquals("xmm0", win.fpReturnReg)
        assertEquals(5, win.defaultCallInsnSize)
        assertEquals(8L, win.defaultStackParamBase)
        assertEquals(16L, win.incomingStackParamBase)
        assertSame(X86Semantics, win.semantics())

        val arm = TargetAbi.DARWIN_AARCH64
        assertTrue(arm.isAarch64)
        assertEquals("x27", arm.heapBaseReg)
        assertEquals("x28", arm.threadReg)
        assertEquals("sp", arm.stackPtrReg)
        assertEquals("x0", arm.intReturnReg)
        assertEquals("v0", arm.fpReturnReg)
        assertEquals((0..7).map { "x$it" }, arm.javaIntParams)
        assertEquals((0..7).map { "v$it" }, arm.javaFpParams)
        assertEquals(4, arm.defaultCallInsnSize)
        assertEquals(8L, arm.defaultStackParamBase)
        assertEquals(8L, arm.incomingStackParamBase)
        assertSame(Aarch64Semantics, arm.semantics())
        assertFalse(arm.isFpReg("sp"))
    }

    @Test fun coreSignatureLocationsUseEightIntRegistersBeforeSpillingOnAarch64() {
        val sig = CoreSignature(
            owner = "Demo",
            name = "run",
            params = listOf("int", "int", "int", "int", "int", "int", "int", "int", "int", "int"),
            returnType = "int",
            isStatic = false,
            isPublic = true
        )
        val x64Locs = sig.locations(abi = TargetAbi.LINUX_AMD64)
        assertEquals(11, x64Locs.size)
        assertEquals(Loc.Reg("rdi"), x64Locs[0].first)
        assertEquals(Loc.Reg("r9"), x64Locs[5].first)
        assertEquals(Loc.Slot(8L), x64Locs[6].first)
        assertEquals(Loc.Slot(40L), x64Locs[10].first)

        val armLocs = sig.locations(abi = TargetAbi.DARWIN_AARCH64)
        assertEquals(11, armLocs.size)
        assertEquals(Loc.Reg("x0"), armLocs[0].first)
        assertEquals(Loc.Reg("x7"), armLocs[7].first)
        assertEquals(Loc.Slot(8L), armLocs[8].first)
        assertEquals(Loc.Slot(16L), armLocs[9].first)
        assertEquals(Loc.Slot(24L), armLocs[10].first)
    }

    @Test fun windowsSignatureLocationsUseWin64OrderAndFourXmmRegs() {
        val intSig = CoreSignature(
            "Example", "sum8",
            List(8) { "int" }, "int",
            isStatic = true, isPublic = true
        )
        val winIntLocs = intSig.locations(TargetAbi.WINDOWS_AMD64)
        assertEquals(
            listOf(
                Loc.Reg("rdx"), Loc.Reg("r8"), Loc.Reg("r9"),
                Loc.Reg("rdi"), Loc.Reg("rsi"), Loc.Reg("rcx"),
                Loc.Slot(8), Loc.Slot(16)
            ),
            winIntLocs.map { it.first }
        )

        val fpSig = CoreSignature(
            "Example", "sum6d",
            listOf("int", "double", "double", "double", "double", "double", "double"),
            "double", isStatic = true, isPublic = true
        )
        val winFpLocs = fpSig.locations(TargetAbi.WINDOWS_AMD64)
        assertEquals(
            listOf(
                Loc.Reg("rdx"),
                Loc.Reg("xmm0"), Loc.Reg("xmm1"), Loc.Reg("xmm2"), Loc.Reg("xmm3"),
                Loc.Slot(8), Loc.Slot(16)
            ),
            winFpLocs.map { it.first }
        )

        val linuxFpLocs = fpSig.locations(TargetAbi.LINUX_AMD64)
        assertEquals(
            listOf(
                Loc.Reg("rdi"),
                Loc.Reg("xmm0"), Loc.Reg("xmm1"), Loc.Reg("xmm2"),
                Loc.Reg("xmm3"), Loc.Reg("xmm4"), Loc.Reg("xmm5")
            ),
            linuxFpLocs.map { it.first }
        )
    }

    @Test fun windowsInstanceSignaturePlacesReceiverInRdx() {
        val sig = CoreSignature(
            "Example", "compute",
            listOf("int", "double"), "void",
            isStatic = false, isPublic = true
        )
        val locs = sig.locations(TargetAbi.WINDOWS_AMD64)
        assertEquals(
            listOf(
                Loc.Reg("rdx") to "Example",
                Loc.Reg("r8") to "int",
                Loc.Reg("xmm0") to "double"
            ),
            locs
        )
    }

    @Test fun windowsEntryReadsExcludeXmm4ThroughXmm7() {
        val flow = NativeValueFlow.create(
            listOf(
                NativeValueFlow.Instruction(0, 4, "addsd", "xmm0, xmm4"),
                NativeValueFlow.Instruction(4, 3, "mov", "eax, edx"),
                NativeValueFlow.Instruction(7, 1, "ret", "")
            )
        )!!
        val winReads = Signatures.entryReads(flow, TargetAbi.WINDOWS_AMD64)
        assertTrue("rdx" in winReads)
        assertTrue("xmm0" in winReads)
        assertFalse("xmm4" in winReads, "xmm4 is not a Windows SVM Java parameter register")

        val linuxReads = Signatures.entryReads(flow, TargetAbi.LINUX_AMD64)
        assertTrue("xmm4" in linuxReads, "xmm4 is a Linux SVM Java parameter register")
    }

    @Test fun ssaBuilderWithWindowsAbiCapturesWin64ParamRegistersAtCalls() {
        val flow = NativeValueFlow.create(
            listOf(
                NativeValueFlow.Instruction(0, 3, "mov", "eax, edx"),
                NativeValueFlow.Instruction(3, 3, "add", "eax, r8d"),
                NativeValueFlow.Instruction(6, 3, "mov", "edx, eax"),
                NativeValueFlow.Instruction(9, 5, "call", "0x200"),
                NativeValueFlow.Instruction(14, 1, "ret", "")
            )
        )!!
        val ssa = SsaBuilder(flow, TargetAbi.WINDOWS_AMD64).build()
        assertTrue(ssa.unsupported.isEmpty(), ssa.unsupported.toString())
        val call = ssa.blocks.values.flatMap { it.stmts }.filterIsInstance<Stmt.Call>().single()
        assertTrue(TargetAbi.WINDOWS_AMD64.intArgLoc(0) in call.site.env)
        assertTrue(TargetAbi.WINDOWS_AMD64.intArgLoc(1) in call.site.env)
        assertFalse(Loc.Reg("xmm4") in call.site.env)
        assertEquals(14L, TargetAbi.WINDOWS_AMD64.callReturnIp(9L, flow))
    }

    @Test fun threadLocalWithAbiRestoresPreviousAbiOnExitAndException() {
        assertEquals(TargetAbi.LINUX_AMD64, TargetAbi.current())
        val inner = TargetAbi.withAbi(TargetAbi.DARWIN_AARCH64) {
            assertEquals(TargetAbi.DARWIN_AARCH64, TargetAbi.current())
            assertEquals(TargetAbi.DARWIN_AARCH64.argLocs, SsaBuilder.ARGUMENT_REGISTERS)
            "ok"
        }
        assertEquals("ok", inner)
        assertEquals(TargetAbi.LINUX_AMD64, TargetAbi.current())

        assertFailsWith<IllegalStateException> {
            TargetAbi.withAbi(TargetAbi.DARWIN_AARCH64) {
                assertEquals(TargetAbi.DARWIN_AARCH64, TargetAbi.current())
                throw IllegalStateException("boom")
            }
        }
        assertEquals(TargetAbi.LINUX_AMD64, TargetAbi.current())
    }

    @Test fun crossArchPredicatesRecognizeBothX64AndAarch64Registers() {
        assertTrue(TargetAbi.isHeapBase(Loc.Reg("r14")))
        assertTrue(TargetAbi.isHeapBase(Loc.Reg("x27")))
        assertFalse(TargetAbi.isHeapBase(Loc.Reg("x0")))
        assertTrue(TargetAbi.isThread(Loc.Reg("r15")))
        assertTrue(TargetAbi.isThread(Loc.Reg("x28")))
        assertTrue(TargetAbi.isSp(Loc.Reg("rsp")))
        assertTrue(TargetAbi.isSp(Loc.Reg("sp")))
        assertTrue(TargetAbi.isIntReturn(Loc.Reg("rax")))
        assertTrue(TargetAbi.isIntReturn(Loc.Reg("x0")))
        assertTrue(TargetAbi.isFpReturn(Loc.Reg("xmm0")))
        assertTrue(TargetAbi.isFpReturn(Loc.Reg("v0")))
        assertTrue(TargetAbi.isFpRegName("xmm7"))
        assertTrue(TargetAbi.isFpRegName("v31"))
        assertFalse(TargetAbi.isFpRegName("x0"))
        assertFalse(TargetAbi.isFpRegName("sp"))
    }
}
