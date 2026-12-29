package io.vlinx.image.analyzer.test

import io.vlinx.image.analyzer.NativeImageAnalyzer
import io.vlinx.image.analyzer.ExceptionHandlerDecoder
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.ir1.analysis.*
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.TestInstance
import kotlin.test.*

/** Real native metadata plus adversarial IR mutations; no expected Java template. */
@TestInstance(TestInstance.Lifecycle.PER_CLASS)
class NativeInlineThrowableCauseTest {
    private lateinit var method:Method
    private lateinit var flow:NativeValueFlow
    private lateinit var binding:NativeInlineThrowableCause.Binding
    private val cause=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rax")),NativeValueFlow.Encoding.ADDRESS)
    private var entry=0L
    private var causeType=""
    @BeforeAll fun nativeFixture() {
        org.junit.jupiter.api.Assumptions.assumeTrue(java.io.File("output/bin/threadtest-x86_64").isFile, "Optional native fixture not present")
        val analyzer=NativeImageAnalyzer("output/bin/threadtest-x86_64");analyzer.init()
        val binary=analyzer.binaryFile;binary.initSvmMapping()
        val info=binary.svmMapping().getMappedMethods().values.single{it.qualifiedName=="ThreadTest.lambda\$main\$0"}
        method=binary.getMethod(info.address,false)!!
        val native=NativeStaticInitialization.graph(method)!!
        val clause=native.exceptionTargets.values.flatten().distinct().mapNotNull{ExceptionHandlerDecoder.decode(method,it)}
            .flatMap{it.clauses}.single()
        entry=clause.bodyAddr;causeType=clause.exceptionType!!
        flow=NativeCaughtValue.flow(native,entry)!!
        binding=flow.region(setOf(entry),Long.MAX_VALUE).mapNotNull{at ->
            NativeInlineThrowableCause.at(method,flow,entry,at,cause,causeType)
        }.single()
    }
    private fun changed(at:Long,mnemonic:String,operands:String):NativeValueFlow = NativeValueFlow.create(
        flow.instructions.values.map{if(it.address==at)it.copy(mnemonic=mnemonic,operands=operands)else it},entryArguments=true,
        terminatingCalls=flow.terminatingCalls,preservedCalls=flow.preservedCalls,entryPointerRegisters=setOf("rax"))!!
    private fun prove(candidate:NativeValueFlow)=NativeInlineThrowableCause.at(method,candidate,entry,binding.unwind,cause,causeType)
    @Test fun fullNativeCauseConstructorIsProved() {
        assertEquals("java.lang.RuntimeException",binding.type)
        assertNotNull(prove(flow))
    }
    @Test fun lostCauseAndReversedMessageBranchAreRejected() {
        val slot=NativeThrowableFactory.causeSlot(method.binaryFile)!!
        val causeStore=flow.instructions.values.single { i ->
            val memory=i.args.firstOrNull()?.let(NativeValueFlow::memory)
            i.op=="mov"&&memory?.offset==slot&&memory.index==null&&
                flow.pointer(i.address,NativeValueFlow.Location.Register(memory.base))==binding.receiver&&
                NativeValueFlow.register(i.args.last())?.let{flow.pointer(i.address,it)}==cause.copy(encoding=NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
        }
        assertNull(prove(changed(causeStore.address,"mov",causeStore.args.first()+", 0")))
        val message=NativeHeapGetter.field(method.binaryFile,"java.lang.Throwable","getMessage",true)!!
        val guard=flow.instructions.values.single { branch ->
            if(branch.op !in setOf("je","jne","jz","jnz"))false else {
                val test=flow.predecessors[branch.address]?.singleOrNull()?.let(flow.instructions::get)
                test?.op=="test"&&NativeFieldRead.scalar(flow,test.address,test.args.first(),cause)==message
            }
        }
        assertNull(prove(changed(guard.address,if(guard.op in setOf("je","jz"))"jne" else "je",guard.operands)))
    }
    @Test fun observableHeapWriteCannotDisappearIntoConstructor() {
        val at=flow.region(setOf(entry),binding.unwind).sorted().first{flow.instructions[it]?.op=="nop"}
        assertNull(prove(changed(at,"mov","dword ptr [r14 + 4096], 1")))
    }
}
