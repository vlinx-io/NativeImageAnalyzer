package io.vlinx.image.analyzer.ir1.analysis
import io.vlinx.image.analyzer.binfile.Method

/** No Java ABI register or incoming stack argument is consumed on any native
 * path. Calls may preserve registers, so an unused call input alone never kills
 * an incoming value. Unknown calls fail closed; recursive bodies must satisfy the same absence-of-reads proof. */
internal object NativeNoParameters {
    fun unused(flow: NativeValueFlow, register: String, callUnused: (Long, String) -> Boolean): Boolean {
        val todo = ArrayDeque<Long>();todo.add(flow.instructions.keys.minOrNull() ?: return false)
        val seen = hashSetOf<Long>()
        while (todo.isNotEmpty()) {
            val at=todo.removeLast();if(!seen.add(at))continue
            val i=flow.instructions.getValue(at)
            val effect=InsnWriteEffects.of(i.mnemonic,i.operands,false) ?: return false
            if(i.op=="call") {
                val target=NativeValueFlow.number(i.args.first()) ?: return false
                if(!callUnused(target,register))return false
                todo.addAll(flow.successors[at].orEmpty());continue
            }
            if(i.op in setOf("ret","retf"))continue
            if(i.op.startsWith("j")) {
                val target=NativeValueFlow.number(i.args.first()) ?: return false
                if(target !in flow.instructions && !callUnused(target,register))return false
            }
            val zero=i.op in setOf("xor","sub","pxor","xorps","xorpd") && i.args.size==2 && i.args[0]==i.args[1] &&
                NativeValueFlow.register(i.args[0])?.name==register && (NativeScalarEntry.width(i.args[0]) in setOf(4,8) || i.op in setOf("pxor","xorps","xorpd") && i.args[0].matches(Regex("xmm\\d+")))
            if(!zero && register in effect.reads)return false
            if(register !in effect.writes)todo.addAll(flow.successors[at].orEmpty())
        }
        return true
    }
    fun prove(method: Method, flow: NativeValueFlow): Boolean {
        // This supplements void lowering only; it does not infer a lost native
        // return descriptor from an otherwise ambiguous return instruction.
        if(method.nativeReturnType != null && method.nativeReturnType != "void")return false
        if(flow.instructions.values.none { it.op == "call" })return false
        if(NativeVarargsAnalysis(method).stackInputs(method.addr)?.isEmpty()!=true)return false
        val graphs=hashMapOf<Long,NativeValueFlow?>();val results=hashMapOf<Pair<Long,String>,Boolean>()
        val active=hashSetOf<Pair<Long,String>>()
        fun unusedCall(target:Long,register:String):Boolean {
            NativeCallInputs.registers(method,target)?.let { if (register !in it) return true }
            val key=target to register
            results[key]?.let { return it }
            if(key in active)return true
            if(active.size>=128)return false
            active.add(key)
            val body=if(graphs.containsKey(target))graphs[target] else NativeStaticInitialization.graph(method.binaryFile,target,true).also { graphs[target]=it }
            val result=body!=null && unused(body,register,::unusedCall)
            active.remove(key);results[key]=result
            return result
        }
        return (listOf("rdi","rsi","rdx","rcx","r8","r9")+(0..7).map { "xmm$it" }).all { unused(flow,it,::unusedCall) }
    }
}
