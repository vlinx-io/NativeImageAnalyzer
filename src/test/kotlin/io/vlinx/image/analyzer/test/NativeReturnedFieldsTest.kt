package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Instruction
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow.Location
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeReturnedFieldsTest {
    private fun flow(vararg code: String): NativeValueFlow = NativeValueFlow.create(code.mapIndexed { index, text ->
        Instruction(index.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
    })!!
    private val result = Location.Register("rax")

    @Test fun separateAllocationBranchesKeepTheirOwnStores() {
        val graph = flow("je 5", "mov rbx, qword ptr [r15 + 40]", "mov dword ptr [rbx + 8], edi",
            "mov rax, rbx", "jmp 8", "call 100", "mov dword ptr [rax + 8], edi", "nop", "ret")
        val pointer = assertNotNull(graph.pointer(8, result))
        assertTrue(graph.fieldWrites(8, pointer, 8, 4, setOf(1, 5)).missing.isNotEmpty())
        assertEquals(NativeValueFlow.Writes(setOf(2, 6), emptySet()), graph.fieldWritesAt(8, result, 8, 4, setOf(1, 5)))
    }

    @Test fun missingOrPartialStoreOnAnyBranchIsRejected() {
        for (store in listOf("nop", "mov word ptr [rax + 8], di", "mov dword ptr [rax + 10], edi")) {
            val graph = flow("je 5", "mov rbx, qword ptr [r15 + 40]", "mov dword ptr [rbx + 8], edi",
                "mov rax, rbx", "jmp 8", "call 100", store, "nop", "ret")
            assertTrue(graph.fieldWritesAt(8, result, 8, 4, setOf(1, 5)).missing.isNotEmpty(), store)
        }
    }

    @Test fun equalOriginSetsDoNotProveThatTwoPhisAlias() {
        val graph = flow("mov rbx, qword ptr [r15 + 40]", "mov r12, qword ptr [r15 + 40]",
            "mov dword ptr [rbx + 8], 1", "mov dword ptr [r12 + 8], 1", "je 8",
            "mov rax, rbx", "mov rcx, r12", "jmp 10", "mov rax, r12", "mov rcx, rbx",
            "mov dword ptr [rcx + 8], 2", "ret")
        assertEquals(graph.pointer(10, result), graph.pointer(10, Location.Register("rcx")))
        val writes = graph.fieldWritesAt(11, result, 8, 4, setOf(0, 1))
        assertTrue(10L in writes.missing)
        assertTrue(writes.sites.isEmpty())
    }

    @Test fun stackSavedReceiverSurvivesOtherCallButTruncationDoesNot() {
        val code = arrayOf("call 100", "mov dword ptr [rax + 8], edi", "mov qword ptr [rsp + 16], rax",
            "call 200", "mov rax, qword ptr [rsp + 16]", "ret")
        assertEquals(NativeValueFlow.Writes(setOf(1), emptySet()), flow(*code).fieldWritesAt(5, result, 8, 4, setOf(0)))
        code[4] = "mov eax, dword ptr [rsp + 16]"
        assertTrue(flow(*code).fieldWritesAt(5, result, 8, 4, setOf(0)).missing.isNotEmpty())
    }

    @Test fun distinctInstanceStoreCannotInitializeReturnedObject() {
        val graph = flow("mov rbx, qword ptr [r15 + 40]", "mov r12, qword ptr [r15 + 40]",
            "mov dword ptr [r12 + 8], edi", "mov rax, rbx", "ret")
        val writes = graph.fieldWritesAt(4, result, 8, 4, setOf(0))
        assertTrue(writes.sites.isEmpty()); assertTrue(writes.missing.isNotEmpty())
    }

    @Test fun exceptionalCallEdgeCannotSupplyAnAllocationResult() {
        val code = listOf(Instruction(0, 1, "call", "100"), Instruction(1, 1, "mov", "dword ptr [rax + 8], edi"),
            Instruction(2, 1, "ret", ""), Instruction(3, 1, "ret", ""))
        val graph = assertNotNull(NativeValueFlow.create(code, exceptionTargets = mapOf(0L to setOf(3L))))
        assertTrue(graph.fieldWritesAt(3, result, 8, 4, setOf(0)).missing.isNotEmpty())
    }

    @Test fun indexedOverwriteAndClobberedReceiverAreRejected() {
        val indexed = flow("call 100", "mov dword ptr [rax + 8], edi", "mov dword ptr [rax + rcx*4 + 8], esi", "ret")
        assertTrue(indexed.fieldWritesAt(3, result, 8, 4, setOf(0)).missing.isNotEmpty())
        val clobbered = flow("call 100", "mov dword ptr [rax + 8], edi", "call 200", "ret")
        assertTrue(clobbered.fieldWritesAt(3, result, 8, 4, setOf(0, 2)).missing.isNotEmpty())
    }

    @Test fun recordedBootFactoryCoversAllThreeAllocationOrigins() {
        val text = javaClass.getResourceAsStream("/native/constructor-branch-fields.tsv")!!.bufferedReader().use { it.readText() }
        val code = text.lineSequence().filter { it.isNotBlank() }.map {
            val parts = it.split('\t', limit = 4)
            Instruction(parts[0].toLong(), parts[1].toInt(), parts[2], parts.getOrElse(3) { "" })
        }.toList()
        fun graph(instructions: List<Instruction>) = assertNotNull(NativeValueFlow.create(instructions,
            entryArguments = true, terminatingCalls = setOf(33896746),
            preservedCalls = mapOf(33896720L to setOf("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13"))))
        val flow = graph(code)
        val returned = assertNotNull(flow.pointer(33896181, result))
        assertEquals(3, returned.origins.size)
        val births = setOf(33896006L, 33896225L, 33896606L)
        for ((offset, register) in listOf(8L to "rdi", 12L to "rsi", 16L to "rdx")) {
            assertTrue(flow.fieldWrites(33896181, returned, offset, 4, births).missing.isNotEmpty())
            val writes = flow.fieldWritesAt(33896181, result, offset, 4, births)
            assertTrue(writes.missing.isEmpty(), "offset $offset: $writes")
            assertEquals(2, writes.sites.size)
            for (site in writes.sites) {
                val operand = flow.instructions.getValue(site).args.last()
                val value = assertNotNull(flow.pointer(site, assertNotNull(NativeValueFlow.register(operand))))
                assertEquals(NativeValueFlow.Encoding.COMPRESSED_REFERENCE, value.encoding)
                assertEquals(setOf(NativeValueFlow.Origin.Argument(register)), value.origins)
            }
            // Remove either path's real store without changing instruction
            // addresses or CFG edges: coverage must become incomplete.
            for (site in writes.sites) {
                val cut = graph(code.map { if (it.address == site) it.copy(mnemonic = "nop", operands = "") else it })
                assertTrue(cut.fieldWritesAt(33896181, result, offset, 4, births).missing.isNotEmpty())
            }
        }
    }
}
