package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeAllocationTypes
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NativeAllocationTypesTest {
    @Test fun compressedStorageNeedsTheActualReferenceEncodingAndAProvedAllocation() {
        fun stored(vararg suffix: String): String? {
            val code = listOf("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
                "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx") + suffix + "ret"
            val flow = NativeValueFlow.create(code.mapIndexed { i,s -> NativeValueFlow.Instruction(i.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',"")) })!!
            return NativeAllocationTypes(flow,{ if (it==100L) "app.Payload" else null },{null})
                .compressedTypeAt((code.size-1).toLong(),NativeValueFlow.Location.Register("rax"))
        }
        assertEquals("app.Payload",stored("sub rax, r14","shr rax, 3"))
        assertNull(stored("sub rax, r14","shr rax, 2"))
        assertNull(stored("mov eax, eax"))
        assertNull(stored("mov eax, 77"))
        assertNull(stored("mov dword ptr [rax], 0","sub rax, r14","shr rax, 3"))
    }
    private fun infer(vararg code: String, exit: (Long) -> Boolean? = { null }): String? {
        val graph = NativeValueFlow.create(code.mapIndexed { i, s ->
            NativeValueFlow.Instruction(i.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', ""))
        })!!
        return NativeAllocationTypes(graph, { mapOf(100L to "[I", 200L to "java.lang.String")[it] },
            { if (it == 1000L) true else null }, exit).returnedType()
    }

    @Test fun fastAndSlowAllocationsCarryTheSameHubAcrossTheMerge() {
        assertEquals("[I", infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "test ecx, ecx", "je 8",
            "mov dword ptr [rax], edx", "jmp 10", "mov rdi, rdx", "call 1000", "ret"))
    }

    @Test fun aPathReturningThePointerWithoutItsHubIsUnknown() {
        assertNull(infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "test ecx, ecx", "je 7", "mov dword ptr [rax], edx", "ret"))
    }

    @Test fun conflictingHeadersAndAnUntypedCallCannotSupplyAnArrayType() {
        assertNull(infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx", "mov dword ptr [rax], 0", "ret"))
        assertNull(infer("call 900", "ret"))
        assertNull(infer("lea rdi, [r14 + 200]", "sub rdi, r14", "shl rdi, 2", "call 1000", "ret"))
    }

    @Test fun aPreviousLoopIterationDoesNotInitializeANewAllocation() {
        assertNull(infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "test edi, edi", "je 9", "mov dword ptr [rax], edx",
            "dec edi", "jmp 3", "ret"))
    }

    @Test fun payloadStoresDoNotChangeTheEstablishedReferenceType() {
        assertEquals("[I", infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx",
            "mov dword ptr [rax + 4], edi", "mov dword ptr [rax + 8], 7", "ret"))
    }

    @Test fun anUnknownTailExitMayReturnADifferentType() {
        assertNull(infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx", "test ecx, ecx", "je 900", "ret"))
    }

    @Test fun aPreservingTailExitStillRequiresAnInitializedReturnValue() {
        assertEquals("[I", infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "mov dword ptr [rax], edx", "test ecx, ecx", "je 900", "ret",
            exit = { if (it == 900L) true else null }))
        assertNull(infer("lea rdx, [r14 + 100]", "sub rdx, r14", "shl rdx, 2",
            "mov rax, qword ptr [r15 + 40]", "test ecx, ecx", "je 900", "mov dword ptr [rax], edx", "ret",
            exit = { if (it == 900L) true else null }))
    }

    @Test fun regionHubEvidenceDoesNotImportAnEarlierAllocationLifetime() {
        fun graph(vararg code:String)=NativeValueFlow.create(code.mapIndexed{n,s->NativeValueFlow.Instruction(n.toLong(),1,s.substringBefore(' '),s.substringAfter(' ',""))})!!
        fun types(flow:NativeValueFlow)=NativeAllocationTypes(flow,{if(it==100L)"java.lang.Long" else null},{null})
        val full=graph("lea rdx, [r14 + 100]","sub rdx, r14","shl rdx, 2","mov rax, qword ptr [r15 + 40]","mov dword ptr [rax], edx","mov qword ptr [rax + 8], rdi","mov rbx, rax","jmp 3")
        val local=NativeValueFlow.create(full.instructions.values.filter{it.address in 3..6})!!
        assertNull(types(full).typeAt(6,NativeValueFlow.Location.Register("rax")))
        assertNull(types(local).typeAt(6,NativeValueFlow.Location.Register("rax")))
        assertEquals("java.lang.Long",types(local).withRegionHeaders(full)!!.typeAt(6,NativeValueFlow.Location.Register("rax")))
        val changed=NativeValueFlow.create(local.instructions.values.map{if(it.address==4L)it.copy(operands="dword ptr [rax], ecx") else it})!!
        assertNull(types(changed).withRegionHeaders(full))
        val missing=graph("lea rdx, [r14 + 100]","sub rdx, r14","shl rdx, 2","mov rax, qword ptr [r15 + 40]","test edi, edi","je 7","mov dword ptr [rax], edx","mov rbx, rax","jmp 3")
        val window=NativeValueFlow.create(missing.instructions.values.filter{it.address in 3..7})!!
        assertNull(types(window).withRegionHeaders(missing)!!.typeAt(7,NativeValueFlow.Location.Register("rax")))
    }

    @Test fun lengthConsumersRequireAnArrayHubAndTheAllocationContract() {
        fun calls(hub: Long, target: Long): Map<Long, Map<String, String>> {
            val code = listOf("lea rdi, [r14 + $hub]", "sub rdi, r14", "shl rdi, 2", "call $target", "ret")
            val flow = NativeValueFlow.create(code.mapIndexed { i, text ->
                NativeValueFlow.Instruction(i.toLong(), 1, text.substringBefore(' '), text.substringAfter(' ', ""))
            })!!
            return NativeAllocationTypes(flow, { if (it == 100L) "[I" else "java.lang.String" },
                { if (it == 1000L) true else null }).arrayLengthCalls()
        }
        assertEquals(mapOf(3L to mapOf("rsi" to "int")), calls(100, 1000))
        assertEquals(emptyMap(), calls(200, 1000))
        assertEquals(emptyMap(), calls(100, 900))
    }
}
