package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method

internal object NativeArrayAllocation {
    fun prove(method:Method):List<NativeArrayAllocationRegion.Candidate> {
        val flow=NativeStaticInitialization.graph(method)?:return emptyList()
        val scalar=NativeScalarFlow(flow);val arrays=NativeVarargsAnalysis(method)
        return NativeArrayAllocationRegion.discover(method).filter { c ->
            if(!NativeArrayAllocationEffects.prove(flow,c) || !NativeContinuationFlags.unused(flow,c.end))return@filter false
            val outputs=NativeRegionOutputs.live(flow,c.start,c.end,
                {target->NativeStaticInitialization.graph(method.binaryFile,target,false)?.let(NativeSavedRegisters::prove).orEmpty()},
                {target->NativeCallInputs.registers(method,target)},
                {target->NativeTailSafepoint.isPreservingStub(method.binaryFile.svmMapping().getMethodName(target))},
                if(NativeFloatingReturnAbsent.prove(method))setOf("rax") else setOf("rax","xmm0")){arrays.stackInputs(it)}?:return@filter false
            fun low(register:String)=if(register.matches(Regex("r[89]|r1[0-5]"))) register+"d" else "e"+register.removePrefix("r")
            val okay=outputs.all { location ->
                when(location) {
                    is NativeValueFlow.Location.Register -> location.name==c.result ||
                        scalar.sameBits(c.start,location.name,c.end,location.name) ||
                        NativeScalarEntry.register(flow,c.start,low(location.name),4)?.let { entry ->
                            entry==NativeScalarEntry.register(flow,c.end,low(location.name),4) &&
                                NativeRegisterUpperBits.unused(flow,c.end,location.name,{NativeCallInputs.registers(method,it)},{NativeTailSafepoint.isPreservingStub(method.binaryFile.svmMapping().getMethodName(it))})
                        }==true
                    is NativeValueFlow.Location.Stack -> false
                }
            }
            okay
        }
    }
}
