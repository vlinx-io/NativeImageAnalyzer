package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.ExceptionHandlerDecoder
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** Contract and value evidence for an inlined Thread.sleep(long). Region
 * ownership is deliberately separate: these facts alone cannot remove code. */
internal object NativeThreadSleep {
    data class Binding(val call: Long, val millis: Long, val tail: NativeThreadInterrupt.Tail,
                       val caughtEntry: Long, val caughtWrapper: NativeThrowableCause.Binding,
                       val interruptWrapper: NativeThrowableCause.Binding)

    fun prepare(method: Method) {
        val mapping = method.binaryFile.svmMapping()
        if ((0 until method.getAsmInsnsSize()).mapNotNull(method::getAsmInsnByIndex).none { it.mnemonic == "call" && NativeValueFlow.number(it.opStr)?.let(mapping::getMethodName)
                ?.substringBefore('(') == "com.oracle.svm.core.thread.PlatformThreads.sleep1" }) return
        val flow = NativeStaticInitialization.graph(method) ?: return
        for (i in flow.instructions.values.filter { it.op == "call" }) {
            val binding = at(method, flow, i.address)
            if(binding==null) { prepareInline(method,flow,i.address); continue }
            fun name(at: Long) = flow.instructions[at]?.args?.firstOrNull()?.let(NativeValueFlow::number)
                ?.let(mapping::getMethodName)?.substringBefore('(')
            val pointers = listOf("rdi", "rsi").map { register -> flow.pointer(binding.interruptWrapper.constructor,
                NativeValueFlow.Location.Register(register)) ?: return }
            if (!NativePrivateConstruction.prove(flow, binding.tail.interrupted, binding.interruptWrapper.constructor,
                    pointers, { at -> when (name(at)) {
                        "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
                "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance" -> true
                        "java.lang.Throwable.fillInStackTrace" -> mapping.getInlineStack(at + flow.instructions.getValue(at).size)
                            .orEmpty().any { it.className == "java.lang.InterruptedException" && it.methodName == "<init>" }
                        else -> false
                    } }, { it == binding.tail.interrupted })) continue
            val tailFrames = mapping.ipEntriesInRange(i.address + i.size, binding.tail.interrupted)
                .flatMap { mapping.getInlineStack(it.absoluteAddress).orEmpty() }
            if (tailFrames.none { it.qualifiedName == "com.oracle.svm.core.thread.JavaThreads.getAndClearInterrupt" } ||
                tailFrames.none { it.qualifiedName == "java.lang.Thread.interrupted" }) continue
            method.nativeSleepMillis[i.address] = binding.millis
            method.nativeApiBranches.putAll(binding.tail.normalBranches)
        }
    }

    fun at(method: Method, flow: NativeValueFlow, call: Long): Binding? {
        val i = flow.instructions[call]?.takeIf { it.op == "call" } ?: return null
        val target = NativeValueFlow.number(i.args.first()) ?: return null
        val mapping = method.binaryFile.svmMapping()
        if (mapping.getMethodName(target)?.substringBefore('(') != "com.oracle.svm.core.thread.PlatformThreads.sleep1") return null
        val frames = mapping.getInlineStack(call + i.size).orEmpty()
        val lines = frames.filter { it.className == "java.lang.Thread" && it.methodName == "sleep" }
            .map { it.sourceLineNumber }.toSet()
        val overload = PlatformMethodLines.methods("java.lang.Thread").filter {
            it.name == "sleep" && it.isStatic && it.isPublic && it.lines.containsAll(lines)
        }.singleOrNull() ?: return null
        if (lines.isEmpty() || overload.descriptor != "(J)V") return null
        val nanos = NativeWordConstant.value(flow, call, "rdi") ?: return null
        if (nanos <= 0 || nanos % 1_000_000L != 0L) return null
        val tail = NativeThreadInterrupt.tail(flow, call + i.size) ?: return null
        val handler = flow.exceptionTargets[call]?.singleOrNull() ?: return null
        val clause = ExceptionHandlerDecoder.decode(method, handler)?.clauses?.singleOrNull() ?: return null
        if (clause.exceptionType != "java.lang.InterruptedException") return null
        val caught = NativeCaughtValue.flow(flow, clause.bodyAddr) ?: return null
        val caughtReach = caught.region(setOf(clause.bodyAddr), Long.MAX_VALUE)
        val caughtWrapper = caughtReach.mapNotNull { at ->
            if (!NativeCaughtValue.isCaught(caught, at, "rsi")) null else NativeThrowableCause.at(method, flow, at)
        }.singleOrNull() ?: return null
        val directReach = flow.region(setOf(tail.interrupted), Long.MAX_VALUE)
        val allocations = NativeAllocationTypes.forFlow(method.binaryFile, flow)
        val interruptWrapper = directReach.mapNotNull { at ->
            if (flow.instructions[at]?.op != "call" || allocations.typeAt(at,
                    NativeValueFlow.Location.Register("rsi")) != "java.lang.InterruptedException") null
            else NativeThrowableCause.at(method, flow, at)
        }.singleOrNull() ?: return null
        if (interruptWrapper.type != caughtWrapper.type) return null
        return Binding(call, nanos / 1_000_000L, tail, clause.bodyAddr, caughtWrapper, interruptWrapper)
    }
    private fun prepareInline(method:Method,flow:NativeValueFlow,call:Long) {
        val i=flow.instructions[call]?.takeIf{it.op=="call"} ?: return
        val mapping=method.binaryFile.svmMapping()
        fun name(at:Long)=flow.instructions[at]?.takeIf{it.op=="call"}?.args?.firstOrNull()?.let(NativeValueFlow::number)
            ?.let(mapping::getMethodName)?.substringBefore('(')
        if(name(call)!="com.oracle.svm.core.thread.PlatformThreads.sleep1")return
        val lines=mapping.getInlineStack(call+i.size).orEmpty().filter{it.className=="java.lang.Thread"&&it.methodName=="sleep"}
            .map{it.sourceLineNumber}.toSet()
        if(lines.isEmpty()||PlatformMethodLines.methods("java.lang.Thread").filter{it.name=="sleep"&&it.isStatic&&it.isPublic&&it.lines.containsAll(lines)}
            .singleOrNull()?.descriptor!="(J)V")return
        val nanos=NativeWordConstant.value(flow,call,"rdi") ?: return
        if(nanos<=0||nanos%1_000_000L!=0L)return
        val tail=NativeThreadInterrupt.tail(flow,call+i.size) ?: return
        val handler=flow.exceptionTargets[call]?.singleOrNull() ?: return
        val clause=ExceptionHandlerDecoder.decode(method,handler)?.clauses?.singleOrNull() ?: return
        val caughtType=clause.exceptionType ?: return
        if(caughtType!="java.lang.InterruptedException")return
        val caught=NativeCaughtValue.flow(flow,clause.bodyAddr) ?: return
        val cause=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rax")),NativeValueFlow.Encoding.ADDRESS)
        val wrappers=caught.region(setOf(clause.bodyAddr),Long.MAX_VALUE).mapNotNull { at ->
            if(caught.instructions[at]?.op!="call")null else NativeInlineThrowableCause.at(method,caught,clause.bodyAddr,at,cause,caughtType)
        }
        if(wrappers.size!=1)return
        // Rebase the normal path, excluding the exceptional entries into the
        // shared catch body. This slice's seeded RAX is not a caught value:
        // the following proof requires a fresh allocation made inside it.
        val direct=NativeCaughtValue.flow(flow,tail.interrupted) ?: return
        val interrupted=direct.pointer(clause.bodyAddr,NativeValueFlow.Location.Register("rax")) ?: return
        if(NativeAllocationTypes.forFlow(method.binaryFile,direct).typeAt(clause.bodyAddr,NativeValueFlow.Location.Register("rax"))!=caughtType)return
        if(!NativePrivateConstruction.prove(direct,tail.interrupted,clause.bodyAddr,listOf(interrupted),{at ->
            when(name(at)) {
                "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
                "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance" ->
                    interrupted.origins.any{it is NativeValueFlow.Origin.Call&&it.address==at}
                "java.lang.Throwable.fillInStackTrace" -> {
                    val frames=mapping.getInlineStack(at+flow.instructions.getValue(at).size).orEmpty()
                    val ctorLines=frames.filter{it.className==clause.exceptionType&&it.methodName=="<init>"}.map{it.sourceLineNumber}.toSet()
                    direct.pointer(at,NativeValueFlow.Location.Register("rdi"))==interrupted&&ctorLines.isNotEmpty()&&
                        PlatformMethodLines.methods(caughtType).filter{it.name=="<init>"&&it.lines.containsAll(ctorLines)}.singleOrNull()?.descriptor=="()V"
                }
                else -> false
            }
        },{it==tail.interrupted}))return
        val tailFrames=mapping.ipEntriesInRange(call+i.size,tail.interrupted)
            .flatMap{mapping.getInlineStack(it.absoluteAddress).orEmpty()}
        if(tailFrames.none{it.qualifiedName=="com.oracle.svm.core.thread.JavaThreads.getAndClearInterrupt"}||
            tailFrames.none{it.qualifiedName=="java.lang.Thread.interrupted"})return
        method.nativeSleepMillis[call]=nanos/1_000_000L
        method.nativeApiBranches.putAll(tail.normalBranches)
    }
}
