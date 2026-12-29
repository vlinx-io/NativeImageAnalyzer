package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.BinaryFile
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.codegen.PlatformMethodLines

/** Distinguish a receiver-field wrapper from scalar overloads by native loads.
 * The wrapper bytecode is obtained only from the bootstrap class loader.
 */
internal object PlatformReceiverWrapper {
    fun select(binary:BinaryFile,target:Long,owner:String,name:String,shapes:List<PlatformMethodLines.Shape>):PlatformMethodLines.Shape? {
        val shape=shapes.filter{it.isPublic && !it.isStatic && it.parameterCount==0}.singleOrNull()?:return null
        if(shapes.any{it!=shape && (!it.isStatic || it.descriptor.getOrNull(1) !in setOf('I','J','F','D','S','B','C','Z'))})return null
        val code=PlatformBytecode.methods(owner).singleOrNull{it.name==name && it.descriptor==shape.descriptor}?.instructions?:return null
        if(code.map{it.opcode}!=listOf(42,180,184,176))return null
        val field=code[1].member?:return null;val callee=code[2].member?:return null
        if(field.owner!=owner || field.descriptor !in setOf("I","J") || callee.owner!=owner || callee.name!=name || callee.descriptor!="(${field.descriptor})${shape.descriptor.substringAfter(')')}")return null
        val raw=NativeStaticInitialization.graph(binary,target)?:return null
        val f=NativeValueFlow.create(raw.instructions.values.toList(), entryArguments=true,
            exceptionTargets=raw.exceptionTargets, terminatingCalls=raw.terminatingCalls,
            preservedCalls=raw.preservedCalls, entryPointerRegisters=setOf("rdi"))?:return null
        val receiver=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.Argument("rdi")),NativeValueFlow.Encoding.ADDRESS)
        val bytes=if(field.descriptor=="J")8 else 4
        // A signed decimal conversion of the receiver field corroborates this
        // wrapper; a scalar overload cannot dereference its incoming number.
        val negations=f.instructions.values.filter{it.op=="neg" && NativeScalarEntry.width(it.args[0])==bytes}
        val reads=negations.mapNotNull{NativeFieldRead.scalar(f,it.address,it.args[0],receiver)}.distinct()
        if(reads.size!=1 || reads.single().bytes!=bytes || reads.single().offset<=0)return null
        val frames=binary.svmMapping().getAllInlineContextsForRange(target,binary.svmMapping().getNextMethodAddr(target)).values.flatten()
        if(frames.none{it.qualifiedName==callee.owner+"."+callee.name})return null
        return shape
    }
}
