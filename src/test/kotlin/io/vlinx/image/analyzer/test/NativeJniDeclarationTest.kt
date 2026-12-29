package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.NativeImageAnalyzer
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.TestInstance
import kotlin.test.*

@TestInstance(TestInstance.Lifecycle.PER_CLASS)
class NativeJniDeclarationTest {
    private lateinit var analyzer: NativeImageAnalyzer
    private lateinit var method: Method
    @BeforeAll fun nativeFixture() {
        org.junit.jupiter.api.Assumptions.assumeTrue(java.io.File("output/bin/exceptiontest-x86_64").isFile, "Optional native fixture not present")
        analyzer=NativeImageAnalyzer("output/bin/exceptiontest-x86_64");analyzer.init()
        val binary=analyzer.binaryFile;binary.initSvmMapping()
        val entry=binary.svmMapping().getMappedMethods().values.single { it.qualifiedName=="ExceptionTest.invokeDivide" }
        method=binary.getMethod(entry.address,false)!!
    }
    @Test fun linkageMetadataAndIndirectCallProveTheDeclaration() {
        assertEquals("static native void invokeDivide();",NativeJniDeclaration.declaration(method))
    }
    @Test fun unrelatedIndirectTargetCannotBecomeANativeDeclaration() {
        val flow=NativeStaticInitialization.graph(method)!!
        val call=flow.instructions.values.single { it.op=="call" && NativeValueFlow.number(it.args.first())==null }
        val changed=NativeValueFlow.create(flow.instructions.values.map { if(it.address==call.address)it.copy(operands="rdi") else it },
            entryArguments=true,exceptionTargets=flow.exceptionTargets,terminatingCalls=flow.terminatingCalls,preservedCalls=flow.preservedCalls)!!
        assertNull(NativeJniDeclaration.declaration(method,changed))
    }
    @Test fun ordinaryMethodsAreNotNativeDeclarations() {
        val binary=analyzer.binaryFile
        for(name in listOf("main","<clinit>")) {
            val entry=binary.svmMapping().getMappedMethods().values.single { it.qualifiedName=="ExceptionTest.$name" }
            assertNull(NativeJniDeclaration.declaration(binary.getMethod(entry.address,false)!!))
        }
    }
    @Test fun substitutedLoaderRetainsItsActualLibraryArgument() {
        val binary=analyzer.binaryFile
        val entry=binary.svmMapping().getMappedMethods().values.single { it.qualifiedName=="ExceptionTest.<clinit>" }
        val initializer=binary.getMethod(entry.address,false)!!
        NativeLibraryLoad.prepare(initializer)
        val call=initializer.nativeApiCalls.values.single()
        assertEquals("java.lang.System.loadLibrary",call.name)
        assertEquals("\"excep\"",call.constantOperands[0].toString())
        NativeLibraryLoad.prepare(method)
        assertTrue(method.nativeApiCalls.isEmpty())
    }
    @Test fun applicationMappingDefinesTheRecoverableJniBoundary() {
        val applicationMethods=analyzer.binaryFile.svmMapping().getMappedMethods().values
            .filter { it.className=="ExceptionTest" }.map { it.methodName }.toSet()
        assertEquals(setOf("<clinit>","invokeDivide","main"),applicationMethods)
    }
}
