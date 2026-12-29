package io.vlinx.image.analyzer.ir1.analysis

import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformArrayGetter
import io.vlinx.image.analyzer.util.ClassNameUtils

/** Lift a defensive getter only after proving both its memory operation and
 * every region-produced value still live at its native continuation. */
internal object NativeArrayCopyApi {
    fun prepare(method:Method) {
        val flow=NativeStaticInitialization.graph(method) ?: return
        val candidates=flow.instructions.keys.filter { NativeForwardArrayCopy.prove(flow,it)!=null }
        if(candidates.isEmpty())return
        val arrays=NativeVarargsAnalysis(method)
        val scalar=NativeScalarFlow(flow)
        val saved=hashMapOf<Long,Set<String>>()
        for(head in candidates) {
            val proof=NativeCompleteArrayCopy.prove(method.binaryFile,flow,head) ?: continue
            val end=proof.copy.end
            val outputs=NativeRegionOutputs.live(flow,proof.fieldLoad,end, { target ->
                saved.getOrPut(target) { NativeStaticInitialization.graph(method.binaryFile,target,false)?.let(NativeSavedRegisters::prove).orEmpty() }
            }, { target -> NativeCallInputs.registers(method,target) }) { target ->
                arrays.stackInputs(target) ?: run {
                    // Public bootstrap ABI, corroborated by native method metadata.
                    // Only a complete register-only signature can discharge this
                    // obligation when an internal jump table prevents CFG analysis.
                    val abi=PlatformFloatingAbi.at(method.binaryFile,target)
                    val info=method.binaryFile.svmMapping().getMethodInfo(target)
                    val shape=if(abi==null || info==null)null else
                        io.vlinx.image.analyzer.codegen.PlatformMethodLines.methods(info.className).filter {
                            it.name==info.methodName && PlatformFloatingAbi.signature(info.className,it)==abi
                        }.singleOrNull()
                    if(shape?.isPublic==true && abi!!.arguments.keys.all { NativeValueFlow.register(it)!=null })emptySet() else null
                }
            } ?: continue
            val contract=PlatformArrayGetter.contracts(proof.ownerType).singleOrNull { it.getter==proof.getter } ?: continue
            val bindings=outputs.map { location ->
                val length=when {
                    flow.pointer(end,location)==proof.target -> false
                    scalar.value(end,location)==proof.length -> true
                    else -> return@map null
                }
                val operand=when(location) {
                    is NativeValueFlow.Location.Register -> location.name
                    is NativeValueFlow.Location.Stack -> "${if(location.bytes==4) "dword" else if(location.bytes==8) "qword" else return@map null} ptr [rsp + ${location.offset}]"
                }
                NativeApiCall.ResultBinding(operand,length)
            }
            if(bindings.isEmpty() || bindings.any { it==null })continue
            // Reusing the returned Java reference at native aliases requires a
            // single dynamic allocation. Repeated loop allocations have distinct
            // identities despite sharing the same static origin addresses.
            val todo=ArrayDeque<Long>();todo.addAll(flow.successors[proof.fieldLoad].orEmpty())
            val seen=hashSetOf<Long>();var repeated=false
            while(todo.isNotEmpty()) {
                val at=todo.removeLast()
                if(at==proof.fieldLoad){repeated=true;break}
                if(seen.add(at))todo.addAll(flow.successors[at].orEmpty())
            }
            if(!repeated) {
                method.nativeArrayResults[proof.fieldLoad]=proof.target
                method.nativeArrayLengths[proof.fieldLoad]=proof.length
                method.nativeArrayFlow=flow
            }
            method.nativeApiCalls[proof.fieldLoad]=NativeApiCall("${proof.ownerType}.${proof.getter}",
                ClassNameUtils.descriptorToType(contract.field.descriptor),listOf(proof.ownerOperand),end,
                arrayDescriptor=contract.field.descriptor,resultBindings=bindings.filterNotNull())
        }
    }

}
