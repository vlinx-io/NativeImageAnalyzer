package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.codegen.PlatformMethodLines
import io.vlinx.image.analyzer.ir1.analysis.PlatformFloatingAbi
import io.vlinx.image.analyzer.ir1.analysis.NativeFloatingParameters
import io.vlinx.image.analyzer.ir1.analysis.NativeValueFlow
import org.junit.jupiter.api.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class PlatformFloatingAbiTest {
    @Test fun descriptorOrderIsPreservedAcrossIndependentRegisterBanks() {
        val shape = PlatformMethodLines.Shape("f", "(IDFD)D", false, emptySet())
        val signature = PlatformFloatingAbi.signature("Example", shape)!!
        assertEquals(listOf("rdi", "rsi", "xmm0", "xmm1", "xmm2"), signature.arguments.keys.toList())
        assertEquals(listOf("Example", "int", "double", "float", "double"), signature.arguments.values.toList())
        assertEquals("double", signature.returnType)
        assertEquals(mapOf("rdi" to "Example", "rsi" to "int"),
            PlatformFloatingAbi.signature("Example", shape.copy(descriptor = "(I)V"))!!.arguments)
        assertNull(PlatformFloatingAbi.signature("Example", shape.copy(descriptor = "(Ljava/lang/Object;)V")))
        assertNull(PlatformFloatingAbi.signature("Example", shape.copy(descriptor = "(II)V", isPublic = false)))
    }
    @Test fun booleanConstructorArgumentsKeepTheirCheckedContract() {
        val shape = PlatformMethodLines.methods("java.io.FileWriter").single { it.name == "<init>" && it.descriptor == "(Ljava/lang/String;Z)V" }
        val signature = PlatformFloatingAbi.signature("java.io.FileWriter", shape)!!
        assertEquals(mapOf("rdi" to "java.io.FileWriter", "rsi" to "java.lang.String", "rdx" to "boolean"), signature.arguments)
        assertEquals(setOf("java.io.IOException"), signature.checkedExceptions)
        assertNull(PlatformFloatingAbi.signature("Example", shape.copy(isPublic = false)))
    }
    @Test fun aCallReadsItsFirstFloatingArgumentWithoutAnExplicitMove() {
        val flow = NativeValueFlow.create(listOf(NativeValueFlow.Instruction(0, 1, "call", "100"),
            NativeValueFlow.Instruction(1, 1, "ret", "")))!!
        assertEquals(mapOf("xmm0" to "double"), NativeFloatingParameters.discover(flow, mapOf(0L to mapOf("xmm0" to "double"))))
        val signature = PlatformFloatingAbi.signature("Example", PlatformMethodLines.Shape("f", "(DDDDDDDDDF)V", true, emptySet()))!!
        assertEquals(listOf("qword ptr [rsp + 8]", "dword ptr [rsp + 16]"), signature.arguments.keys.toList().takeLast(2))
        assertEquals("void", signature.returnType)
    }
}
