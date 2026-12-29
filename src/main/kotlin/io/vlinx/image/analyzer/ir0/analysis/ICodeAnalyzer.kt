package io.vlinx.image.analyzer.ir0.analysis

import io.vlinx.image.analyzer.binfile.block.BlockNode
import io.vlinx.image.analyzer.ir0.variable.Variable

interface ICodeAnalyzer {


    val dataRegisters: List<String>
    val floatRegisters: List<String>
    val paramRegisters: List<String>
    val specialRegisters: List<String>
    val zeroRegisters: List<String>
        get() = emptyList()
    val floatCommands: List<String>


    val biasRegister: String
    val tlabRegister: String
    val stackRegister: String
    val ipRegister: String
    val retRegister: String

    val options: AnalysisOptions


    var regParamsSize: Int
    var regFloatParamsSize: Int

    val skipMethodNames: List<String>
        get() = listOf<String>(
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewOutOfBoundsExceptionWithArgs",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNegativeArraySizeException",
            "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewIllegalArgumentExceptionWithArgs",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewAssertionErrorNullary",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArrayStoreException",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewArithmeticException",
            "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewNullPointerException",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewDivisionByZeroException",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastException",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewIntrinsicOutOfBoundsException",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewClassCastExceptionWithArgs",
            "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
            "com.oracle.svm.core.jdk.NativeLibrarySupport.getImageDirectory",
            "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters",
            "java.util.ImmutableCollections\$AbstractImmutableCollection.add",
            "java.util.concurrent.locks.AbstractQueuedSynchronizer.signalNext",
            "java.nio.charset.CoderResult.malformedForLength"
        )

    fun analyze()

    fun analyzeAsmInsns(blockNode: BlockNode, processNewBlock: Boolean)

    fun handleOpStr(opStr: String): List<String> {
        var opStr = opStr.removePrefix("[").removeSuffix("]")
        opStr = opStr.replace(" ", "")
        return opStr.split("+")
    }

}