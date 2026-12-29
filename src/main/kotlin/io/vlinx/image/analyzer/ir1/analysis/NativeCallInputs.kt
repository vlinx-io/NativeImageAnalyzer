package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.binfile.Method

/** Conservative register-input contracts of bootstrap and SVM calls.
 * Private descriptors bound machine inputs; they do not authorize lifting a
 * private implementation call to a public Java API. Runtime contracts follow
 * the SVM foreign-call targets and Java declarations, including saved-register
 * exception stubs whose spill prologue is not their Java argument list. */
internal object NativeCallInputs {
    private val cache=java.util.WeakHashMap<BinaryFile,MutableMap<Long,Set<String>?>>()
    fun registers(method:Method,target:Long):Set<String>? = registers(method.binaryFile,target)
    fun registers(binary:BinaryFile,target:Long):Set<String>? = synchronized(cache) {
        val entries=cache.getOrPut(binary){hashMapOf()}
        if(target in entries)return@synchronized entries[target]
        entries[target]=null // recursive dependencies remain unknown
        val result=compute(binary,target);entries[target]=result;result
    }
    private fun compute(binary:BinaryFile,target:Long):Set<String>? {
        val abi = io.vlinx.image.analyzer.core.TargetAbi.of(binary)
        val gp = abi.javaIntParams
        val fp = abi.javaFpParams
        fun ints(n: Int) = gp.take(n).toSet()
        val info=binary.svmMapping().getMethodInfo(target) ?: return null
        if (info.className == "com.oracle.svm.core.code.FactoryThrowMethodHolder") return NativeFactoryThrowInputs.prove(binary,target)
        if (info.className == "com.oracle.svm.core.snippets.ImplicitExceptions") {
            val count = when(info.methodName) {
                "createNullPointerException", "createIntrinsicOutOfBoundsException", "createIncompatibleClassChangeError", "createDivisionByZeroException", "createIntegerOverflowException", "createLongOverflowException", "createAssertionErrorNullary", "throwNewNullPointerException", "throwNewIntrinsicOutOfBoundsException", "throwNewClassCastException", "throwNewArrayStoreException", "throwNewIncompatibleClassChangeError", "throwNewArithmeticException", "throwNewDivisionByZeroException", "throwNewIntegerOverflowException", "throwNewLongOverflowException", "throwNewAssertionErrorNullary", "throwCachedNullPointerException", "throwCachedOutOfBoundsException", "throwCachedClassCastException", "throwCachedArrayStoreException", "throwCachedIncompatibleClassChangeError", "throwCachedIllegalArgumentException", "throwCachedNegativeArraySizeException", "throwCachedArithmeticException", "throwCachedAssertionError" -> 0
                "createArrayStoreException", "createIllegalArgumentException", "createNegativeArraySizeException", "createAssertionErrorObject", "throwNewArrayStoreExceptionWithArgs", "throwNewIllegalArgumentExceptionWithArgs", "throwNewNegativeArraySizeException", "throwNewAssertionErrorObject" -> 1
                "createOutOfBoundsException", "createClassCastException", "throwNewOutOfBoundsExceptionWithArgs", "throwNewClassCastExceptionWithArgs" -> 2
                else -> null
            }
            if(count != null)return ints(count)
        }
        // SVM implementations of the zero-argument System clocks. Retain the
        // receiver slot conservatively; no floating or further Java arguments.
        if (info.className in setOf("com.oracle.svm.core.posix.darwin.DarwinTimeUtil", "com.oracle.svm.core.posix.linux.LinuxTimeUtil", "com.oracle.svm.core.windows.WindowsTimeUtil") &&
            info.methodName in setOf("nanoTime", "currentTimeMillis")) return ints(1)
        // SVM allocation foreign-call contracts: hub, and optionally array length.
        when(info.qualifiedName) {
            "com.oracle.svm.core.thread.PlatformThreads.parkCurrentPlatformOrCarrierThread" -> return ints(2)
            "com.oracle.svm.core.thread.PlatformThreads.unpark" -> return ints(1)
            "com.oracle.svm.core.thread.ThreadData.acquire" -> return ints(1)
            "com.oracle.svm.core.jdk.VMErrorSubstitutions.doShutdown" -> return ints(3)
            "com.oracle.svm.core.log.RealLog.newline" -> return ints(1)
            "com.oracle.svm.core.log.RealLog.string" -> return ints(4)
            "com.oracle.svm.core.log.RealLog.rawBytes" -> return ints(4)
            "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters",
            "com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithCalleeSavedRegisters" -> return ints(2)
            "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray",
            "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewArray" -> return ints(2)
            "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
            "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance" -> return ints(1)
            "com.oracle.svm.core.genscavenge.graal.BarrierSnippets.postWriteBarrierStub" -> return ints(2)
            "com.oracle.svm.core.genscavenge.graal.BarrierSnippets.arrayRangePostWriteBarrierStub" -> return ints(3)
        }
        if (info.qualifiedName in setOf(
            "com.oracle.svm.core.thread.Safepoint.enterSlowPathSafepointCheck",
            "com.oracle.svm.core.thread.SafepointSlowpath.enterSlowPathSafepointCheckCalleeSavedCCONV",
            "com.oracle.svm.core.thread.SafepointSlowpath.enterSlowPathSafepointCheckRegularCCONV",
            "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
            "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError")) return emptySet()
        if (info.className.startsWith("com.oracle.svm.enterprise.core.") &&
            info.methodName == "enterSlowPathSafepointCheckObject") return setOf(abi.intReturnReg)
        PlatformFloatingAbi.at(binary,target)?.let { fabi ->
            if(!fabi.isStatic && fabi.arguments.values.singleOrNull()==info.className)return fabi.arguments.keys.toSet()
            val matching=io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(info.className).filter {
                it.name==info.methodName && PlatformFloatingAbi.signature(info.className,it)==fabi
            }.singleOrNull()
            if(matching?.isPublic==true)return fabi.arguments.keys.mapNotNull { NativeValueFlow.register(it, abi.isAarch64)?.name }.toSet()
        }
        // These foreign exception stubs take the failing index and length in
        // integer registers. Vector spills in their prologue save machine state.
        if(info.qualifiedName in setOf(
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwNewOutOfBoundsExceptionWithArgs",
            "com.oracle.svm.core.snippets.ImplicitExceptions.throwCachedOutOfBoundsExceptionWithArgs"))return ints(2)
        val shapes=io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(info.className).filter { it.name==info.methodName }
        if(shapes.isEmpty())return null
        // Union all bootstrap overloads when native line metadata does not select
        // one. Include private overloads: access visibility does not change ABI slots.
        val inputs=linkedSetOf<String>()
        for(shape in shapes) {
            var general=if(shape.isStatic)0 else 1;var floating=0;var at=1
            if(!shape.isStatic)inputs.add(gp[0])
            while(shape.descriptor[at]!=')') {
                val first=shape.descriptor[at]
                while(shape.descriptor[at]=='[')at++
                at=if(shape.descriptor[at]=='L')shape.descriptor.indexOf(';',at)+1 else at+1
                if(first in setOf('F','D')) {if(floating<fp.size)inputs.add(fp[floating++])}
                else {if(general<gp.size)inputs.add(gp[general++])}
            }
        }
        val flow=NativeStaticInitialization.graph(binary,target)
        return if(flow==null)inputs else inputs.filterNot { register ->
            NativeUnusedRegisterInput.prove(flow,register,{registers(binary,it)}){ target ->
                val name=binary.svmMapping().getMethodName(target)
                NativeTailSafepoint.isPreservingStub(name) || name in setOf(
                    "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwNewStackOverflowError",
                    "com.oracle.svm.core.graal.snippets.StackOverflowCheckImpl.throwCachedStackOverflowError")
            }
        }.toSet()
    }

}
