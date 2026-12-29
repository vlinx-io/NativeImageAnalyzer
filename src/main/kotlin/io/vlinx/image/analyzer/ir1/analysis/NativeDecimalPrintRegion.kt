package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method
import io.vlinx.image.analyzer.codegen.PlatformBytecode
import io.vlinx.image.analyzer.ir0.analysis.data.instance.StringInstanceInfo

/** Native data-flow boundaries for an inlined integral println in a loop.
 * Inline frames identify the bootstrap contract; private allocation, output
 * arguments, scheduled scalar updates and continuation liveness delimit it. */
internal object NativeDecimalPrintRegion {
 data class Proof(val start:Long,val end:Long,val argument:String,val receiver:Long,val updates:Map<String,Int>,val members:Set<Long>)
 fun prepare(method:Method) {
  for(proof in discover(method)) {
   val receiver=method.binaryFile.getInstanceFromHeap(proof.receiver)?.value?:continue
   method.nativeApiCalls[proof.start]=NativeApiCall("java.io.PrintStream.println","void",listOf("0",proof.argument),proof.end,resultBindings=emptyList()).also {
    it.constantOperands=mapOf(0 to receiver);it.registerOperands=setOf(1);it.intUpdates=proof.updates
   }
   method.nativeScalarCalls.add(proof.start)
  }
 }
 fun discover(method:Method):List<Proof> {
  val binary=method.binaryFile;val mapping=binary.svmMapping()
  val full=NativeStaticInitialization.graph(method)?:return emptyList()
  val scalar=NativeScalarFlow(full)
  val normal=NativeValueFlow.create(full.instructions.values.toList(),terminatingCalls=full.terminatingCalls,preservedCalls=full.preservedCalls)?:return emptyList()
  fun name(i:NativeValueFlow.Instruction)=i.args.firstOrNull()?.let(NativeValueFlow::number)?.let(mapping::getMethodName)?.substringBefore('(')
  fun frames(i:NativeValueFlow.Instruction)=if(!mapping.hasIPEntryAt(i.address+i.size))emptyList() else mapping.getInlineStack(i.address+i.size).orEmpty()
  val result=arrayListOf<Proof>()
  val types=NativeAllocationTypes.forFlow(binary,full)
  for(chars in full.instructions.values.filter{it.op=="call" && name(it) in setOf("java.lang.Integer.getChars","java.lang.Long.getChars")}) {
   fun fail(reason:String) { if(System.getenv("NIA_DECIMAL_TRACE")!=null)System.err.println("DECIMAL_REGION ${chars.address.toString(16)} $reason") }
   val owner=name(chars)!!.substringBeforeLast('.')
   val width=if(owner=="java.lang.Integer")4 else 8
   val codes=PlatformBytecode.methods(owner).filter{it.name=="getChars"}
   if(codes.size!=1 || codes.single().access and 8==0 || codes.single().descriptor!=(if(width==4)"(II[B)I" else "(JI[B)I")) {fail("getChars descriptor");continue}
   val inline=frames(chars)
   val chain=inline.map{it.className+"."+it.methodName}
   val begin=chain.windowed(3).indexOf(listOf(owner+".toString","java.lang.String.valueOf","java.io.PrintStream.println"))
   if(begin<0)continue
   val site=inline.drop(begin+2)
   fun sameSite(i:NativeValueFlow.Instruction)=frames(i).takeLast(site.size)==site
   val roots=if(width==4)scalar.value(chars.address,"edi")?.takeIf{it.offset==0}?.atom?.let{setOf(it.address)} else scalar.wordDefinitions(chars.address,"rdi")?.map{it.address}?.toSet()
   val load=roots?.singleOrNull()?.let(full.instructions::get)?:continue
   val memory=load.args.lastOrNull()?.let(NativeValueFlow::memory)?:continue
   if(load.op!="mov" || memory.bytes!=width || memory.index==null || memory.scale!=width || memory.offset!=8L ||
       types.typeAt(load.address,NativeValueFlow.Location.Register(memory.base))!=(if(width==4)"[I" else "[J"))continue
   val array=full.pointer(load.address,NativeValueFlow.Location.Register(memory.base))?:continue
   val start=load.address+load.size
   val headers=normal.instructions.keys.filter{normal.predecessors[it].orEmpty().size>1}.filter{h->NativeNaturalLoop.prove(normal,h)?.members?.contains(chars.address)==true}
   val end=headers.singleOrNull()?:run{fail("headers ${headers.map{it.toString(16)}}");null}?:continue
   val region=full.region(setOf(start),end)-end
   if(region.any{it!=start && full.predecessors[it].orEmpty().any{p->p !in region}})continue
   val local=NativeValueFlow.create(full.instructions.values.filter{it.address in region},exceptionTargets=full.exceptionTargets.filterKeys{it in region},terminatingCalls=full.terminatingCalls.intersect(region),preservedCalls=full.preservedCalls.filterKeys{it in region})?:continue
   val localTypes=NativeAllocationTypes.forRegion(binary,full,local)?:continue
   val localScalar=NativeScalarFlow(local)
   val calls=region.map(full.instructions::getValue).filter{it.op=="call"}
   val write=calls.singleOrNull{name(it)=="java.io.BufferedWriter.write"}?:continue
   val newline=calls.singleOrNull{name(it)=="java.io.Writer.write"}?:continue
   if(!sameSite(write)||!sameSite(newline)||frames(newline).none{it.className=="java.io.BufferedWriter"&&it.methodName=="newLine"})continue
   val text=local.pointer(write.address,NativeValueFlow.Location.Register("rsi"))?:continue
   val bytes=local.pointer(chars.address,NativeValueFlow.Location.Register("rdx"))?:continue
   if(localTypes.typeAt(write.address,NativeValueFlow.Location.Register("rsi"))!="java.lang.String" || localTypes.typeAt(chars.address,NativeValueFlow.Location.Register("rdx"))!="[B")continue
   val payload=region.map(full.instructions::getValue).singleOrNull{i->
    val dst=i.args.firstOrNull()?.let(NativeValueFlow::memory)
    i.op=="mov" && dst?.bytes==4 && dst.index==null && dst.offset>0 && local.pointer(i.address,NativeValueFlow.Location.Register(dst.base))==text &&
        i.args.last().let(NativeValueFlow::register)?.let{local.pointer(i.address,it)}==bytes.copy(encoding=NativeValueFlow.Encoding.COMPRESSED_REFERENCE)
   }?:continue
   val textBirths=text.origins.mapNotNull{when(it){is NativeValueFlow.Origin.Call->it.address;is NativeValueFlow.Origin.ThreadLocalLoad->it.address;else->null}}.toSet()
   val textOffset=NativeValueFlow.memory(payload.args[0])!!.offset
   val coverage=local.fieldWrites(write.address,text,textOffset,4,textBirths)
   if(textBirths.size!=text.origins.size || coverage.missing.isNotEmpty() || coverage.sites!=setOf(payload.address))continue
   val extent=NativeAllocationExtent.prove(local,text)?:run{fail("String extent");null}?:continue
   val length=localScalar.value(chars.address,"esi")?:run{fail("length");null}?:continue
   val commits=NativeDynamicArrayExtent.commits(local,bytes,length,1)?:run{fail("byte extent");null}?:continue
   val fast=bytes.copy(origins=bytes.origins.filterIsInstance<NativeValueFlow.Origin.ThreadLocalLoad>().toSet())
   val normalScalar=NativeScalarFlow(normal)
   val fills=NativeArrayZeroing.prove(normal,fast,1){at,op->normalScalar.value(at,op)==normalScalar.value(chars.address,"esi")}.filter{region.containsAll(it.members)}
   if(fills.isEmpty()){fail("zero fills");continue}
   val decode=scalar.wordDefinitions(write.address,"rdi")?.singleOrNull()?.let{full.instructions[it.address]}?:continue
   val decoded=decode.args.lastOrNull()?.let(NativeValueFlow::memory)?:continue
   if(decode.op!="lea"||decoded.base!="r14"||decoded.index==null||decoded.scale!=8||decoded.offset!=0L)continue
   val field=scalar.value(decode.address,decoded.index)?.takeIf{it.offset==0}?.atom?.address?.let(full.instructions::get)?:continue
   val fieldMemory=field.args.lastOrNull()?.let(NativeValueFlow::memory)?:continue
   if(field.op!="mov"||fieldMemory.base!="r14"||fieldMemory.index!=null||fieldMemory.bytes!=4)continue
   val receivers=(4L..128L step 4).map{fieldMemory.offset-it}.filter{it>0 && it%8==0L && binary.heapObjectClassName(it)=="java.io.PrintStream" &&
       binary.readHeapReference(it,fieldMemory.offset-it)?.let(binary::heapObjectClassName)=="java.io.BufferedWriter"}
   val receiver=receivers.singleOrNull()?:run{fail("receiver $receivers");null}?:continue
   val lock=binary.findReachableHeapObject(receiver,"java.util.concurrent.locks.ReentrantLock\$NonfairSync")?:run{fail("lock");null}?:continue
   val fd=binary.findReachableHeapObject(receiver,"java.io.FileDescriptor")?.let(binary::readStandardStreamFd)?:run{fail("descriptor");null}?:continue
   if(fd !in setOf(1,2))continue
   val line=full.pointer(newline.address,NativeValueFlow.Location.Register("rsi"))?.origins?.singleOrNull() as? NativeValueFlow.Origin.ImageObject?:run{fail("line pointer");null}?:continue
   if((binary.getInstanceFromHeap(line.offset)?.value as? StringInstanceInfo)?.value !in setOf("\n","\r\n"))continue
   val allowed=setOf(owner+".getChars","java.io.BufferedWriter.write","java.io.Writer.write","java.io.BufferedWriter.flushBuffer","sun.nio.cs.StreamEncoder.flushBuffer",
       "java.util.concurrent.locks.AbstractQueuedSynchronizer.acquire","java.util.concurrent.locks.AbstractQueuedSynchronizer.release","java.util.concurrent.locks.AbstractQueuedSynchronizer.signalNext","java.lang.Thread.interrupt",
       "com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewArray","com.oracle.svm.core.genscavenge.ThreadLocalAllocation.slowPathNewInstance",
       "com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewArray","com.oracle.svm.core.genscavenge.graal.GenScavengeAllocationSupport.slowNewInstance")
   if(calls.any{i->
     if(name(i)=="com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters")i.address !in full.terminatingCalls
     else !sameSite(i) || when {
      NativeValueFlow.number(i.args[0])==null -> !NativeVirtualDispatch.nonFloating(method,full,i.address)
      i.address in full.terminatingCalls -> false
      name(i)=="com.oracle.svm.core.snippets.ImplicitExceptions.createNullPointerException" -> false
      else -> name(i) !in allowed
     }
    }){fail("call effects");continue}
   val explicit=calls.filter{name(it)=="com.oracle.svm.core.snippets.ImplicitExceptions.createNullPointerException" && NativeExplicitExceptionTransfer.handler(full,it.address)!=null}.map{it.address}.toSet()
   val outputNormal=NativeValueFlow.create(full.instructions.values.toList(),terminatingCalls=full.terminatingCalls+explicit,preservedCalls=full.preservedCalls)?:continue
   if(chars.address in outputNormal.region(setOf(chars.address+chars.size),end) || write.address in outputNormal.region(setOf(write.address+write.size),end) || newline.address in outputNormal.region(setOf(newline.address+newline.size),end))continue
   if(end in outputNormal.region(setOf(start),write.address) || end in outputNormal.region(setOf(write.address+write.size),newline.address)){fail("output bypass");continue}
   val disjoint=NativeMemoryDisjoint(local)
   val lockPointer=NativeValueFlow.Pointer(setOf(NativeValueFlow.Origin.ImageObject(lock)),NativeValueFlow.Encoding.ADDRESS)
   val okay=region.all{at->
    val i=full.instructions.getValue(at);val mem=i.args.firstOrNull()?.let(NativeValueFlow::memory)
    when {
     i.op in setOf("cmp","test","lea","nop") || i.op.startsWith("prefetch") || mem==null -> true
     mem.base=="rsp" && mem.index==null -> i.op=="mov" || i.op=="lock add"&&NativeValueFlow.number(i.args.last())==0L
     at in extent.commits || at in commits || fills.any{it.store==at} -> true
     mem.base=="r14" && mem.index==null && mem.offset>=lock && mem.offset+mem.bytes<=lock+20 -> i.op in setOf("mov","lock cmpxchg")
     i.op=="mov" && mem.bytes==1 && mem.index!=null && NativeValueFlow.number(i.args.last())==0L &&
       (disjoint.excludes(at,mem,text,extent.bytes)||disjoint.excludes(at,mem,lockPointer,20)) -> true
     i.op!="mov" || mem.index!=null -> false
     else -> {
      val pointer=local.pointer(at,NativeValueFlow.Location.Register(mem.base))
      pointer!=null && pointer.encoding==NativeValueFlow.Encoding.ADDRESS && pointer.origins.isNotEmpty() &&
       (text.origins.containsAll(pointer.origins)&&mem.offset>=0&&mem.offset+mem.bytes<=extent.bytes ||
        bytes.origins.containsAll(pointer.origins)&&mem.bytes==4&&mem.offset in setOf(0L,4L))
     }
    }.also{if(!it)fail("store ${at.toString(16)} ${i.mnemonic} ${i.operands}")}
   }
   if(!okay)continue
   val arrays=NativeVarargsAnalysis(method)
   val outputs=NativeRegionOutputs.live(full,start,end,{target->NativeStaticInitialization.graph(binary,target,false)?.let(NativeSavedRegisters::prove).orEmpty()},
     {target->NativeCallInputs.registers(method,target)}, {target->NativeTailSafepoint.isPreservingStub(mapping.getMethodName(target))},
     if(NativeFloatingReturnAbsent.prove(method))setOf("rax") else setOf("rax","xmm0"),
     {at,slot->NativeCallerStackExit.excludes(full,at,slot){target->mapping.getMethodName(target)=="com.oracle.svm.core.snippets.ExceptionUnwind.unwindExceptionWithoutCalleeSavedRegisters"}},
     {at->NativeVirtualDispatch.inputs(method,full,at)}){target->arrays.stackInputs(target)}?:continue
   val updates=linkedMapOf<String,Int>()
   val tails=full.predecessors[end].orEmpty().filter{it in region}
   val arrayCreation by lazy { NativeArrayAllocation.prove(method).singleOrNull{it.owner==array && it.members.none{at->at in region}} }
   val preserve=outputs.all{loc->
    val op=when(loc){is NativeValueFlow.Location.Stack->"dword ptr [rsp + ${loc.offset}]";is NativeValueFlow.Location.Register->if(loc.name.matches(Regex("r[89]|r1[0-5]")))loc.name+"d" else "e"+loc.name.drop(1)}
    val delta=NativeRegionIntTransfer.delta(full,start,end,op)
    when {
     loc is NativeValueFlow.Location.Stack -> loc.bytes==4 && delta==0
     delta!=null && loc is NativeValueFlow.Location.Register && (tails.all{NativeZeroExtended32.prove(full,it,loc)} || NativeRegisterUpperBits.unused(full,end,loc.name,{NativeCallInputs.registers(method,it)},{NativeTailSafepoint.isPreservingStub(mapping.getMethodName(it))})) -> {
      if(delta!=0 || !NativeZeroExtended32.prove(full,start,loc))updates[op]=delta
      true
     }
     loc is NativeValueFlow.Location.Register && scalar.sameBits(start,loc.name,end,loc.name) && scalar.wordDefinitions(start,loc.name)?.all{it.address !in region}==true -> {
      val pointer=full.pointer(start,loc)
      pointer!=null && (pointer.origins.singleOrNull() is NativeValueFlow.Origin.ImageObject || pointer==array && arrayCreation!=null)
     }
     else -> false
    }.also{if(!it)fail("output $loc delta=$delta")}
   }
   if(!preserve || !NativeContinuationFlags.unused(full,end))continue
   result.add(Proof(start,end,load.args[0],receiver,updates,region))
  }
  return result
 }
}
