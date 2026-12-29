package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.ir1.analysis.NativeOptionalArrayInput
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.*

class NativeOptionalArrayInputTest {
    private fun prove(code: List<String>, nullable: Boolean = false, knownParser: Boolean = true): List<NativeOptionalArrayInput.Proof> {
        val flow = NativeValueFlow.create(code.mapIndexed { n, s ->
            NativeValueFlow.Instruction(n.toLong(), 1, s.substringBefore(' '), s.substringAfter(' ', "")) }, entryArguments = true)!!
        return NativeOptionalArrayInput(flow) { at ->
            when (flow.instructions[at]?.args?.firstOrNull()) {
                "100" -> if (knownParser) "java.lang.Integer.parseInt" else "app.parse"
                "200" -> "com.oracle.svm.core.snippets.ImplicitExceptions." +
                    if (nullable) "createNullPointerException" else "createDivisionByZeroException"
                else -> null
            }
        }.prove()
    }
    private fun parsing() = mutableListOf("cmp dword ptr [rdi + 4], 0", "je 12",
        "mov edi, dword ptr [rdi + 8]", "lea rdi, [r14 + rdi*8]", "mov esi, 10", "call 100",
        "mov edi, eax", "test edi, edi", "je 12", "mov eax, 10", "idiv edi", "ret", "call 200", "ret")

    @Test fun absentInputAndParsedZeroMustReachTheSameFactory() {
        val code = parsing()
        val proof = prove(code).single()
        assertEquals(5L, proof.parse)
        assertEquals(2L, proof.read)
        assertFalse(proof.takeGood)
        code[6] = "mov edi, 2"
        assertTrue(prove(code).isEmpty())
    }
    @Test fun unknownParsersAndObservableBypassStoresAreRejected() {
        assertTrue(prove(parsing(), knownParser = false).isEmpty())
        val code = parsing()
        code[12] = "mov dword ptr [r14 + 64], 1"
        assertTrue(prove(code).isEmpty())
    }
    @Test fun optionalStringRequiresMatchingValueAndCoderFields() {
        val code = mutableListOf("cmp dword ptr [rdi + 4], 0", "je 16", "mov ecx, dword ptr [rdi + 8]",
            "test ecx, ecx", "je 16", "mov edi, dword ptr [r14 + rcx*8 + 4]", "test edi, edi", "je 16",
            "mov edi, dword ptr [r14 + rdi*8 + 4]", "movsx ecx, byte ptr [r14 + rcx*8 + 12]",
            "mov eax, edi", "shr eax, cl", "ret", "nop", "nop", "nop", "call 200", "ret")
        val proof = prove(code, nullable = true).single()
        assertNull(proof.parse)
        code[9] = "movsx ecx, byte ptr [r14 + rcx*8 + 8]"
        assertTrue(prove(code, nullable = true).isEmpty())
    }
    @Test fun unrelatedReadsAndTruncatedDecodedReferencesAreRejected() {
        val code = parsing()
        code[4] = "mov edi, edi"
        assertTrue(prove(code).isEmpty())
        code[4] = "mov esi, dword ptr [rax]"
        assertTrue(prove(code).isEmpty())
        code[4] = "mov dil, 1"
        assertTrue(prove(code).isEmpty())
    }
    private fun indexedString(index: Int, branch: String, bound: Int, presentTaken: Boolean) =
        mutableListOf("cmp dword ptr [rdi + 4], $bound", "$branch ${if (presentTaken) 3 else 14}",
            if (presentTaken) "jmp 14" else "nop", "mov ecx, dword ptr [rdi + ${8 + 4 * index}]",
            "test ecx, ecx", "je 14", "mov edi, dword ptr [r14 + rcx*8 + 4]",
            "test edi, edi", "je 14", "mov edi, dword ptr [r14 + rdi*8 + 4]",
            "movsx ecx, byte ptr [r14 + rcx*8 + 12]", "mov eax, edi", "shr eax, cl", "ret",
            "call 200", "ret")

    @Test fun fixedIndicesUseTheExactPresenceBoundaryInEitherDirection() {
        for (index in listOf(1, 4, 17)) {
            for (branch in listOf("jae", "jge", "ja", "jg", "jb", "jl", "jbe", "jle")) {
                val inclusive = branch in setOf("jae", "jge", "jb", "jl")
                val presentTaken = branch in setOf("jae", "jge", "ja", "jg")
                val code = indexedString(index, branch, index + if (inclusive) 1 else 0, presentTaken)
                val proof = prove(code, nullable = true).single()
                assertEquals(index, proof.index)
                assertEquals(presentTaken, proof.takeGood)
                code[3] = "mov ecx, dword ptr [rdi + ${8 + 4 * (index + 1)}]"
                assertTrue(prove(code, nullable = true).isEmpty())
            }
        }
    }
    @Test fun equalityAndDifferentExceptionPathsDoNotProveIndexedDefaults() {
        val code = indexedString(4, "jae", 5, true)
        code[1] = "jne 3"
        assertTrue(prove(code, nullable = true).isEmpty())
        code[1] = "jae 3"
        code[5] = "je 16"
        code.add("call 200")
        assertTrue(prove(code, nullable = true).isEmpty())
    }

}
